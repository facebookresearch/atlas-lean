/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import MathlibExt.Analysis.ODE.BandBarrier
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness

/-!
# A harvested predator–prey system with a refuge depending on both species

Prey $x$ and predators $y$ follow logistic prey growth (rate $r$, carrying capacity $k$), a refuge
that shelters the fraction $my$ of the prey (for $0 \le my \le 1$), Holling type II predation on the
exposed prey $(1 - my)x$ with attack rate $p$ and handling parameter $a$, conversion efficiency
$e$, predator death rate $d$, and harvesting $q_1E_1x$ and $q_2E_2y$ with catchabilities
$q_1, q_2$ and efforts $E_1, E_2$ (`preyRate`, `predatorRate`, `IsSolution`). A quotient by
$1 + ax(1 - my) = 0$ is read as $0$; where $x \ge 0$ and $my \le 1$ this denominator is at least
$1$.

* `IsSolution.pos`: a solution starting with $x, y > 0$ keeps $x, y > 0$ for all later times.
* `IsSolution.mul_lt_one`: for a predator effort $E_2 \ge 0$, a solution starting with $my < 1$
  keeps $my < 1$ for all later times.
* `IsSolution.xi_le`, `IsSolution.bounded`, `IsSolution.eventually_le`: for $E_2 \ge 0$, with
  $\zeta = d + q_2E_2$ and $\kappa = k(r + \zeta - q_1E_1)^2/(4r)$, the function $\xi = x + y/e$
  satisfies $\xi(t) \le \frac{\kappa}{\zeta}(1 - e^{-\zeta t}) + \xi(0)e^{-\zeta t}$; solutions
  starting with $x, y > 0$ stay in the region $x, y > 0$, $\xi \le \max(\kappa/\zeta, \xi(0))$;
  and for every $\varepsilon > 0$ they eventually lie in the region $x, y > 0$,
  $\xi \le \kappa/\zeta + \varepsilon$, a bound independent of the initial data.
* `IsBionomicEquilibrium`, `IsBionomicEquilibrium.rent_eq_zero`, `IsBionomicEquilibrium.prey_eq`,
  `IsBionomicEquilibrium.predator_eq`, `IsBionomicEquilibrium.prey_effort_eq_zero`,
  `IsBionomicEquilibrium.predator_effort_eq_zero`: at a bionomic equilibrium, where both growth
  rates and the total net revenue vanish, if neither fishery makes a loss then the net revenue of
  each fishery vanishes; an operating prey fishery then has $x = c_1/(p_1q_1)$ and an operating
  predator fishery $y = c_2/(p_2q_2)$ (for $p_1q_1, p_2q_2 \ne 0$), and a fishery whose cost per
  unit effort exceeds its revenue per unit effort is closed.
* `hamiltonian`, `hamiltonian_sub_hamiltonian`, `IsInteriorHamiltonianMax`,
  `IsInteriorHamiltonianMax.switching_eq_zero`, `IsInteriorHamiltonianMax.shadowPrice_eq`,
  `IsInteriorHamiltonianMax.shadowPrice_eq_of_steady`: for the discounted revenue
  $\int_0^\infty e^{-\delta t}[(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2]\,dt$, the Hamiltonian is
  affine in the efforts. If at every time $t \ge 0$ the efforts lie strictly inside their bounds
  and maximise the Hamiltonian, then both of its derivatives in the efforts vanish, the shadow
  prices are $e^{\delta t}\lambda_1 = p_1 - c_1/(q_1x)$ and
  $e^{\delta t}\lambda_2 = p_2 - c_2/(q_2y)$ (for $q_1x, q_2y \ne 0$), and at a steady state they
  are constant for $t \ge 0$.
* `singular_prey_iff`, `singular_prey_iff_userCost` and their predator versions: a derivative of
  the Hamiltonian in an effort vanishes exactly when the shadow price has the value above, and
  exactly when the user cost per unit effort equals the marginal profit.

The global stability criterion of the source's Theorem 5.1 is not stated here.

## References

* [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
  depended on both species*][haque2017harvested] (not read; unverified)
-/

public section

namespace Domains.Biology.Dynamics.HarvestedPredatorPreyRefuge

open Real Set Filter Topology

/-- **Parameters of the harvested predator–prey model with refuge.** The prey growth rate $r > 0$,
carrying capacity $k > 0$, attack rate $p$, refuge coefficient $m$ (at predator density $y$ with
$0 \le my \le 1$, the refuge shelters the fraction $my$ of the prey), handling parameter $a \ge 0$,
conversion efficiency $e > 0$, predator death rate $d > 0$, prey catchability $q_1$ and predator
catchability $q_2 \ge 0$. The sign $a \ge 0$ keeps the Holling denominator $1 + ax(1 - my)$ at
least $1$ where $x \ge 0$ and $my \le 1$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 1, model (1.2), p. 3)
(not read; unverified)][haque2017harvested]. -/
structure Params where
  /-- The prey growth rate $r$. -/
  r : ℝ
  /-- The prey carrying capacity $k$. -/
  k : ℝ
  /-- The attack rate $p$. -/
  p : ℝ
  /-- The refuge coefficient $m$. -/
  m : ℝ
  /-- The handling parameter $a$. -/
  a : ℝ
  /-- The conversion efficiency $e$. -/
  e : ℝ
  /-- The predator death rate $d$. -/
  d : ℝ
  /-- The prey catchability $q_1$. -/
  q₁ : ℝ
  /-- The predator catchability $q_2$. -/
  q₂ : ℝ
  r_pos : 0 < r
  k_pos : 0 < k
  a_nonneg : 0 ≤ a
  e_pos : 0 < e
  d_pos : 0 < d
  q₂_nonneg : 0 ≤ q₂

namespace Params

variable (P : Params)

/-- **Prey growth rate of the harvested model with refuge.** For prey density $x$, predator
density $y$ and prey harvesting effort $E_1$, the rate
$rx(1 - x/k) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x$, for the growth rate $r$, carrying
capacity $k$, attack rate $p$, refuge coefficient $m$, handling parameter $a$ and prey
catchability $q_1$, with a quotient by $1 + ax(1 - my) = 0$ read as $0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 1, model (1.2), p. 3)
(not read; unverified)][haque2017harvested]. -/
noncomputable def preyRate (E₁ x y : ℝ) : ℝ :=
  P.r * x * (1 - x / P.k) - P.p * (1 - P.m * y) * x * y / (1 + P.a * x * (1 - P.m * y)) -
    P.q₁ * E₁ * x

/-- **Predator growth rate of the harvested model with refuge.** For prey density $x$, predator
density $y$ and predator harvesting effort $E_2$, the rate
$\frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y$, for the conversion efficiency $e$, attack
rate $p$, refuge coefficient $m$, handling parameter $a$, predator death rate $d$ and predator
catchability $q_2$, with a quotient by $1 + ax(1 - my) = 0$ read as $0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 1, model (1.2), p. 3)
(not read; unverified)][haque2017harvested]. -/
noncomputable def predatorRate (E₂ x y : ℝ) : ℝ :=
  P.e * P.p * (1 - P.m * y) * x * y / (1 + P.a * x * (1 - P.m * y)) - P.d * y - P.q₂ * E₂ * y

/-- **Solutions of the harvested model with refuge.** With constant efforts $E_1, E_2$, a pair of
functions $x, y$ of time such that, at every time $t \ge 0$, with two-sided derivatives (also at
$t = 0$),

$$\dot x = rx\Big(1 - \frac{x}{k}\Big) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x,$$

$$\dot y = \frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y,$$

with $x$, $y$ and their derivatives taken at $t$. Here $r, k, p, m, a, e, d$, $q_1$ and $q_2$ are
the growth rate, carrying capacity, attack rate, refuge coefficient, handling parameter,
conversion efficiency, death rate and catchabilities of the model, and a quotient by zero is read
as $0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 1, model (1.2), and Section 2.1, p. 3)
(not read; unverified)][haque2017harvested]. -/
def IsSolution (E₁ E₂ : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivAt x (P.preyRate E₁ (x t) (y t)) t ∧ HasDerivAt y (P.predatorRate E₂ (x t) (y t)) t

/-- **The prey growth rate, unfolded.** For prey density $x$, predator density $y$ and prey
harvesting effort $E_1$, the prey growth rate of the model is
$rx(1 - x/k) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x$, with a quotient by zero read as $0$.

Source: derived here. -/
theorem preyRate_def (E₁ x y : ℝ) : P.preyRate E₁ x y =
    P.r * x * (1 - x / P.k) - P.p * (1 - P.m * y) * x * y / (1 + P.a * x * (1 - P.m * y)) -
      P.q₁ * E₁ * x := by
  unfold preyRate; rfl

/-- **The predator growth rate, unfolded.** For prey density $x$, predator density $y$ and
predator harvesting effort $E_2$, the predator growth rate of the model is
$\frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y$, with a quotient by zero read as $0$.

Source: derived here. -/
theorem predatorRate_def (E₂ x y : ℝ) : P.predatorRate E₂ x y =
    P.e * P.p * (1 - P.m * y) * x * y / (1 + P.a * x * (1 - P.m * y)) - P.d * y -
      P.q₂ * E₂ * y := by
  unfold predatorRate; rfl

/-- **Solutions, unfolded.** A pair of functions $x, y$ of time is a solution of the model with
efforts $E_1, E_2$ exactly when at every time $t \ge 0$ the functions have the two growth rates
of the model at $(x(t), y(t))$ as derivatives.

Source: derived here. -/
theorem isSolution_iff {E₁ E₂ : ℝ} {x y : ℝ → ℝ} : P.IsSolution E₁ E₂ x y ↔ ∀ t, 0 ≤ t →
    HasDerivAt x (P.preyRate E₁ (x t) (y t)) t ∧
      HasDerivAt y (P.predatorRate E₂ (x t) (y t)) t := by
  unfold IsSolution; rfl

/-! ### Positivity and invariance of the refuge condition -/

/-- **The refuge condition persists.** For the harvested predator–prey model with refuge, with
death rate $d > 0$, predator catchability $q_2 \ge 0$, any refuge coefficient $m$, any prey effort
$E_1$ and a predator effort $E_2 \ge 0$: a solution with $my(0) < 1$ has $my(t) < 1$ for all
$t \ge 0$.

Source: derived here. -/
theorem IsSolution.mul_lt_one {E₁ E₂ : ℝ} (hE₂ : 0 ≤ E₂) {x y : ℝ → ℝ}
    (h : P.IsSolution E₁ E₂ x y) (hm0 : P.m * y 0 < 1) : ∀ t, 0 ≤ t → P.m * y t < 1 :=
  -- The first-hit barrier for the one function `m y` and the level `1`: where `m y = 1`, the
  -- derivative of `m y` is `-(d + q₂ E₂) < 0`.
  fun t ht => MathlibExt.Analysis.ODE.BandBarrier.forall_lt_of_deriv_neg_at_max (ι := Unit)
    (F := fun _ s => P.m * y s) (F' := fun _ s => P.m * P.predatorRate E₂ (x s) (y s))
    (fun _ s hs => ((P.isSolution_iff.mp h) s hs).2.const_mul P.m) (fun _ => hm0)
    (fun _ s _ hs _ => by
      have hrate : P.m * P.predatorRate E₂ (x s) (y s) = -(P.d + P.q₂ * E₂) := by
        rw [predatorRate_def, hs, sub_self]
        linear_combination (-(P.d + P.q₂ * E₂)) * hs
      have := mul_nonneg P.q₂_nonneg hE₂
      linarith [P.d_pos]) t ht ()

-- A function with derivative `g t * d t` at every `t ≥ 0` and `d 0 > 0` stays positive when `g`
-- is continuous near each positive time at which `d` vanishes.
private theorem pos_of_hasDerivAt_eq_mul_near_zero {d g : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivAt d (g t * d t) t)
    (hg : ∀ t, 0 < t → d t = 0 → ∀ᶠ s in 𝓝 t, ContinuousAt g s) (h0 : 0 < d 0) {t : ℝ}
    (ht : 0 ≤ t) : 0 < d t := by
  have hc : ∀ s, 0 ≤ s → ContinuousAt d s := fun s hs => (hd s hs).continuousAt
  -- Continuous induction on `[0, t]` for the set where `d` is positive.
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {u | 0 < d u}) ?_ h0
    (fun u hu => mem_nhdsWithin_of_mem_nhds ((hc u hu.2.1).preimage_mem_nhds (Ioi_mem_nhds hu.1)))
    ⟨ht, le_rfl⟩
  refine isClosed_of_closure_subset fun u hu => ?_
  have huI : u ∈ Icc 0 t := closure_minimal inter_subset_right isClosed_Icc hu
  have hacc : ∀ n ∈ 𝓝 u, ∃ v ∈ n, 0 < d v := fun n hn => by
    obtain ⟨v, hvn, hv, -⟩ := mem_closure_iff_nhds.mp hu n hn
    exact ⟨v, hvn, hv⟩
  have hnn : 0 ≤ d u := by
    by_contra hneg
    obtain ⟨v, hv, hpos⟩ :=
      hacc _ ((hc u huI.1).preimage_mem_nhds (Iio_mem_nhds (not_le.mp hneg)))
    exact (lt_asymm hpos) hv
  refine ⟨hnn.lt_of_ne fun hzero => ?_, huI⟩
  have hu0 : 0 < u := huI.1.lt_of_ne (by rintro rfl; exact h0.ne' hzero.symm)
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.mp (hg u hu0 hzero.symm)
  -- On an interval around `u`, `g` is continuous, so `d` vanishes there.
  have hgc : ContinuousOn g (Icc (max 0 (u - ε / 2)) (u + ε / 2)) := fun s hs =>
    (hεg (show dist s u < ε by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (u - ε / 2), hs.1, hs.2])).continuousWithinAt
  have hz := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Icc hgc
    (fun s hs => hd s ((le_max_left _ _).trans hs.1))
    ⟨max_le hu0.le (by linarith), by linarith⟩ hzero.symm
  obtain ⟨v, hv, hpos⟩ := hacc (Ioo (max 0 (u - ε / 2)) (u + ε / 2))
    (Ioo_mem_nhds (max_lt hu0 (by linarith)) (by linarith))
  exact hpos.ne' (hz v (Ioo_subset_Icc_self hv))

/-- **Solutions starting in the positive quadrant stay positive.** For the harvested predator–prey
model with refuge, with growth rate $r > 0$, carrying capacity $k > 0$, any attack rate $p$, any
refuge coefficient $m$, handling parameter $a \ge 0$, conversion efficiency $e > 0$, death rate
$d > 0$, any prey catchability $q_1$, a predator catchability $q_2 \ge 0$ and any efforts
$E_1, E_2$: a solution with $x(0) > 0$ and $y(0) > 0$ has $x(t) > 0$ and $y(t) > 0$ for all
$t \ge 0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 2.1, title, and Proposition 1, proof, p. 3)
(not read; unverified)][haque2017harvested]; the proof is derived here. -/
theorem IsSolution.pos {E₁ E₂ : ℝ} {x y : ℝ → ℝ} (h : P.IsSolution E₁ E₂ x y) (hx0 : 0 < x 0)
    (hy0 : 0 < y 0) : ∀ t, 0 ≤ t → 0 < x t ∧ 0 < y t := by
  have h' := P.isSolution_iff.mp h
  -- Near a positive time at which the Holling denominator is nonzero, the exposed fraction over
  -- the denominator is continuous.
  have hfrac : ∀ t, 0 < t → 1 + P.a * x t * (1 - P.m * y t) ≠ 0 → ∀ᶠ s in 𝓝 t,
      ContinuousAt x s ∧ ContinuousAt y s ∧
        ContinuousAt (fun s => (1 - P.m * y s) / (1 + P.a * x s * (1 - P.m * y s))) s := by
    intro t ht hD
    have hDc : ContinuousAt (fun s => 1 + P.a * x s * (1 - P.m * y s)) t :=
      continuousAt_const.add ((continuousAt_const.mul (h' t ht.le).1.continuousAt).mul
        (continuousAt_const.sub (continuousAt_const.mul (h' t ht.le).2.continuousAt)))
    filter_upwards [hDc.eventually_ne hD, Ioi_mem_nhds ht] with s hs hs0
    have hxc := (h' s (le_of_lt hs0)).1.continuousAt
    have hyc := (h' s (le_of_lt hs0)).2.continuousAt
    exact ⟨hxc, hyc, (continuousAt_const.sub (continuousAt_const.mul hyc)).div
      (continuousAt_const.add ((continuousAt_const.mul hxc).mul
        (continuousAt_const.sub (continuousAt_const.mul hyc)))) hs⟩
  -- At a zero of `x` the denominator is `1`.
  have hxpos : ∀ t, 0 ≤ t → 0 < x t := fun t ht =>
    pos_of_hasDerivAt_eq_mul_near_zero (d := x)
      (g := fun s => P.r * (1 - x s / P.k) -
        P.p * y s * ((1 - P.m * y s) / (1 + P.a * x s * (1 - P.m * y s))) - P.q₁ * E₁)
      (fun s hs => (h' s hs).1.congr_deriv (by rw [preyRate_def]; ring))
      (fun s hs hxs => by
        filter_upwards [hfrac s hs (by rw [hxs]; simp)] with u hu
        exact ((continuousAt_const.mul (continuousAt_const.sub (hu.1.div_const _))).sub
          ((continuousAt_const.mul hu.2.1).mul hu.2.2)).sub continuousAt_const)
      hx0 ht
  -- At a zero of `y` the denominator is `1 + a x ≥ 1`.
  have hypos : ∀ t, 0 ≤ t → 0 < y t := fun t ht =>
    pos_of_hasDerivAt_eq_mul_near_zero (d := y)
      (g := fun s => P.e * P.p * x s * ((1 - P.m * y s) / (1 + P.a * x s * (1 - P.m * y s))) -
        P.d - P.q₂ * E₂)
      (fun s hs => (h' s hs).2.congr_deriv (by rw [predatorRate_def]; ring))
      (fun s hs hys => by
        have hD : 1 + P.a * x s * (1 - P.m * y s) ≠ 0 := by
          rw [hys, mul_zero, sub_zero, mul_one]
          have := mul_nonneg P.a_nonneg (hxpos s hs.le).le
          exact (by linarith : (0 : ℝ) < 1 + P.a * x s).ne'
        filter_upwards [hfrac s hs hD] with u hu
        exact (((continuousAt_const.mul hu.1).mul hu.2.2).sub continuousAt_const).sub
          continuousAt_const)
      hy0 ht
  exact fun t ht => ⟨hxpos t ht, hypos t ht⟩

/-! ### Uniform boundedness -/

/-- **The constant $\zeta$ of the boundedness estimate.** $\zeta = d + q_2E_2$, for the predator
death rate $d$, the predator catchability $q_2$ and the predator harvesting effort $E_2$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Proposition 1, proof, p. 3)
(not read; unverified)][haque2017harvested]. -/
def zeta (E₂ : ℝ) : ℝ := P.d + P.q₂ * E₂

/-- **The constant $\kappa$ of the boundedness estimate.** $\kappa = k(r + \zeta - q_1E_1)^2/(4r)$
with $\zeta = d + q_2E_2$, for the prey growth rate $r$, the carrying capacity $k$, the prey
catchability $q_1$, the prey harvesting effort $E_1$, the predator death rate $d$, the predator
catchability $q_2$ and the predator harvesting effort $E_2$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Proposition 1, proof, equation (2.1), p. 3)
(not read; unverified)][haque2017harvested]. -/
noncomputable def kappa (E₁ E₂ : ℝ) : ℝ := P.k * (P.r + P.zeta E₂ - P.q₁ * E₁) ^ 2 / (4 * P.r)

/-- **The constant $\zeta$ is positive.** For a predator death rate $d > 0$, a predator catchability
$q_2 \ge 0$ and a predator harvesting effort $E_2 \ge 0$, $\zeta = d + q_2E_2 > 0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Proposition 1, proof, p. 3)
(not read; unverified)][haque2017harvested]. -/
theorem zeta_pos {E₂ : ℝ} (hE₂ : 0 ≤ E₂) : 0 < P.zeta E₂ := by
  have := mul_nonneg P.q₂_nonneg hE₂
  unfold zeta
  linarith [P.d_pos]

/-- For all real $x, y$: the prey rate plus $1/e$ times the predator rate is at most
$-\zeta(x + y/e) + \kappa$. -/
private theorem xi_rate_le (E₁ E₂ x y : ℝ) :
    P.preyRate E₁ x y + P.predatorRate E₂ x y / P.e ≤
      -P.zeta E₂ * (x + y / P.e) + P.kappa E₁ E₂ := by
  have he := P.e_pos.ne'
  -- The predation terms cancel in `x + y / e`.
  have hcancel : P.preyRate E₁ x y + P.predatorRate E₂ x y / P.e + P.zeta E₂ * (x + y / P.e) =
      x * (P.r + P.zeta E₂ - P.q₁ * E₁) - P.r * x ^ 2 / P.k := by
    unfold preyRate predatorRate zeta
    field_simp
    ring
  have hquad : x * (P.r + P.zeta E₂ - P.q₁ * E₁) - P.r * x ^ 2 / P.k ≤ P.kappa E₁ E₂ := by
    have hsq : P.kappa E₁ E₂ - (x * (P.r + P.zeta E₂ - P.q₁ * E₁) - P.r * x ^ 2 / P.k) =
        (2 * P.r * x - P.k * (P.r + P.zeta E₂ - P.q₁ * E₁)) ^ 2 / (4 * P.r * P.k) := by
      unfold kappa
      field_simp [P.r_pos.ne', P.k_pos.ne']
      ring
    have : 0 ≤ (2 * P.r * x - P.k * (P.r + P.zeta E₂ - P.q₁ * E₁)) ^ 2 / (4 * P.r * P.k) := by
      have := P.r_pos
      have := P.k_pos
      positivity
    linarith
  linarith

/-- **The estimate of the boundedness proposition.** For the harvested predator–prey model with
refuge, with growth rate $r > 0$, carrying capacity $k > 0$, handling parameter $a \ge 0$,
conversion efficiency $e > 0$, death rate $d > 0$, predator catchability $q_2 \ge 0$, any prey
effort $E_1$ and a predator effort $E_2 \ge 0$, every solution satisfies, for $\xi = x + y/e$ and
all $t \ge 0$, $\xi(t) \le \frac{\kappa}{\zeta}(1 - e^{-\zeta t}) + \xi(0)e^{-\zeta t}$, where
$\zeta = d + q_2E_2$, $\kappa = k(r + \zeta - q_1E_1)^2/(4r)$ and $q_1$ is the prey catchability; no
sign of the densities is assumed.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Proposition 1, proof, p. 3)
(not read; unverified)][haque2017harvested]. -/
theorem IsSolution.xi_le {E₁ E₂ : ℝ} (hE₂ : 0 ≤ E₂) {x y : ℝ → ℝ} (h : P.IsSolution E₁ E₂ x y)
    {t : ℝ} (ht : 0 ≤ t) :
    x t + y t / P.e ≤ P.kappa E₁ E₂ / P.zeta E₂ * (1 - exp (-P.zeta E₂ * t)) +
      (x 0 + y 0 / P.e) * exp (-P.zeta E₂ * t) := by
  have hζ := P.zeta_pos hE₂
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun s => x s + y s / P.e)
      (P.preyRate E₁ (x s) (y s) + P.predatorRate E₂ (x s) (y s) / P.e) s :=
    fun s hs => ((P.isSolution_iff.mp h) s hs).1.add
      (((P.isSolution_iff.mp h) s hs).2.div_const P.e)
  have hg := le_gronwallBound_of_liminf_deriv_right_le (f := fun s => x s + y s / P.e)
    (f' := fun s => P.preyRate E₁ (x s) (y s) + P.predatorRate E₂ (x s) (y s) / P.e)
    (δ := x 0 + y 0 / P.e) (K := -P.zeta E₂) (ε := P.kappa E₁ E₂) (a := 0) (b := t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs r hr => (hd s hs.1).hasDerivWithinAt.liminf_right_slope_le hr) le_rfl
    (fun s _ => P.xi_rate_le E₁ E₂ (x s) (y s)) t ⟨ht, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hζ.ne'), sub_zero] at hg
  have : P.kappa E₁ E₂ / -P.zeta E₂ * (exp (-P.zeta E₂ * t) - 1) =
      P.kappa E₁ E₂ / P.zeta E₂ * (1 - exp (-P.zeta E₂ * t)) := by
    rw [div_neg]
    ring
  linarith

/-- **Solutions starting in the positive quadrant are bounded.** For the harvested predator–prey
model with refuge, with growth rate $r > 0$, carrying capacity $k > 0$, any refuge coefficient $m$,
handling parameter $a \ge 0$, conversion efficiency $e > 0$, death rate $d > 0$, predator
catchability $q_2 \ge 0$, any prey catchability $q_1$ and prey effort $E_1$, and a predator effort
$E_2 \ge 0$: a solution with $x(0) > 0$ and $y(0) > 0$ has, for all $t \ge 0$, $x(t) > 0$,
$y(t) > 0$ and $x(t) + y(t)/e \le \max(\kappa/\zeta, x(0) + y(0)/e)$, where $\zeta = d + q_2E_2$
and $\kappa = k(r + \zeta - q_1E_1)^2/(4r)$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Proposition 1, p. 3) (not read; unverified)][haque2017harvested]; the
positivity is proved here. -/
theorem IsSolution.bounded {E₁ E₂ : ℝ} (hE₂ : 0 ≤ E₂) {x y : ℝ → ℝ}
    (h : P.IsSolution E₁ E₂ x y) (hx0 : 0 < x 0) (hy0 : 0 < y 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < x t ∧ 0 < y t ∧
      x t + y t / P.e ≤ max (P.kappa E₁ E₂ / P.zeta E₂) (x 0 + y 0 / P.e) := by
  obtain ⟨hx, hy⟩ := IsSolution.pos P h hx0 hy0 t ht
  refine ⟨hx, hy, (IsSolution.xi_le P hE₂ h ht).trans ?_⟩
  have hζ := P.zeta_pos hE₂
  have he0 : 0 < exp (-P.zeta E₂ * t) := exp_pos _
  have he1 : exp (-P.zeta E₂ * t) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith)
  have h1 := le_max_left (P.kappa E₁ E₂ / P.zeta E₂) (x 0 + y 0 / P.e)
  have h2 := le_max_right (P.kappa E₁ E₂ / P.zeta E₂) (x 0 + y 0 / P.e)
  nlinarith

/-- **Solutions starting in the positive quadrant are uniformly bounded.** For the harvested
predator–prey model with refuge, with growth rate $r > 0$, carrying capacity $k > 0$, handling
parameter $a \ge 0$, conversion efficiency $e > 0$, death rate $d > 0$, predator catchability
$q_2 \ge 0$, any prey catchability $q_1$ and prey effort $E_1$, a predator effort $E_2 \ge 0$ and
every $\varepsilon > 0$, every solution with $x(0) > 0$ and $y(0) > 0$ eventually lies in the
region $x > 0$, $y > 0$, $x + y/e \le \kappa/\zeta + \varepsilon$, whose bound does not depend on
the initial data; here $\zeta = d + q_2E_2$ and $\kappa = k(r + \zeta - q_1E_1)^2/(4r)$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Proposition 1, p. 3) (not read; unverified)][haque2017harvested]. -/
theorem IsSolution.eventually_le {E₁ E₂ : ℝ} (hE₂ : 0 ≤ E₂) {x y : ℝ → ℝ}
    (h : P.IsSolution E₁ E₂ x y) (hx0 : 0 < x 0) (hy0 : 0 < y 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, 0 < x t ∧ 0 < y t ∧ x t + y t / P.e ≤ P.kappa E₁ E₂ / P.zeta E₂ + ε := by
  have hζ := P.zeta_pos hE₂
  have hlim : Tendsto (fun t => (x 0 + y 0 / P.e - P.kappa E₁ E₂ / P.zeta E₂) *
      exp (-P.zeta E₂ * t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => exp (-P.zeta E₂ * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => P.zeta E₂ * t) atTop atTop :=
        tendsto_id.const_mul_atTop hζ
      refine (tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun t => ?_
      simp only [Function.comp, neg_mul]
    simpa using this.const_mul (x 0 + y 0 / P.e - P.kappa E₁ E₂ / P.zeta E₂)
  filter_upwards [hlim.eventually (Iio_mem_nhds hε), eventually_ge_atTop 0] with t ht ht0
  obtain ⟨hx, hy⟩ := IsSolution.pos P h hx0 hy0 t ht0
  refine ⟨hx, hy, ?_⟩
  have := IsSolution.xi_le P hE₂ h ht0
  nlinarith

/-! ### Bionomic equilibria -/

/-- **Net revenue of the two fisheries.** For prey and predator densities $x, y$, harvesting efforts
$E_1, E_2$, catchabilities $q_1, q_2$, prices $p_1, p_2$ per unit biomass and costs $c_1, c_2$ per
unit effort, $(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2$: the sum of the net revenue
$\pi_x = (p_1q_1x - c_1)E_1$ of the prey fishery and the net revenue $\pi_y = (p_2q_2y - c_2)E_2$
of the predator fishery.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 6, p. 7) (not read; unverified)][haque2017harvested]. -/
def netRevenue (p₁ p₂ c₁ c₂ E₁ E₂ x y : ℝ) : ℝ :=
  (p₁ * P.q₁ * x - c₁) * E₁ + (p₂ * P.q₂ * y - c₂) * E₂

/-- **Bionomic equilibrium.** For the harvested predator–prey model with refuge, with prices
$p_1, p_2$ per unit biomass, costs $c_1, c_2$ per unit effort and catchabilities $q_1, q_2$: a
point $(x, y, E_1, E_2)$ of densities and harvesting efforts at which both growth rates of the
model vanish and the total net revenue vanishes, $(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2 = 0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 6, equations (6.1)–(6.3), p. 7)
(not read; unverified)][haque2017harvested]; here the growth rates themselves, not the per-capita
rates, are set to zero. -/
def IsBionomicEquilibrium (p₁ p₂ c₁ c₂ x y E₁ E₂ : ℝ) : Prop :=
  P.preyRate E₁ x y = 0 ∧ P.predatorRate E₂ x y = 0 ∧ P.netRevenue p₁ p₂ c₁ c₂ E₁ E₂ x y = 0

/-- **Bionomic equilibria, unfolded.** A point $(x, y, E_1, E_2)$ is a bionomic equilibrium for
prices $p_1, p_2$ and costs $c_1, c_2$ exactly when both growth rates of the model vanish there and
$(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2 = 0$.

Source: derived here. -/
theorem isBionomicEquilibrium_iff {p₁ p₂ c₁ c₂ x y E₁ E₂ : ℝ} :
    P.IsBionomicEquilibrium p₁ p₂ c₁ c₂ x y E₁ E₂ ↔ P.preyRate E₁ x y = 0 ∧
      P.predatorRate E₂ x y = 0 ∧ (p₁ * P.q₁ * x - c₁) * E₁ + (p₂ * P.q₂ * y - c₂) * E₂ = 0 := by
  unfold IsBionomicEquilibrium netRevenue; rfl

/-- **Without losses, each fishery breaks even at a bionomic equilibrium.** At a bionomic
equilibrium $(x, y, E_1, E_2)$ with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort and
catchabilities $q_1, q_2$, if neither fishery makes a loss, $(p_1q_1x - c_1)E_1 \ge 0$ and
$(p_2q_2y - c_2)E_2 \ge 0$, then the net revenue of each fishery vanishes:
$(p_1q_1x - c_1)E_1 = 0$ and $(p_2q_2y - c_2)E_2 = 0$. The no-loss hypotheses are needed: a zero
total net revenue alone allows one fishery's loss to offset the other's profit.

Source: derived here. -/
theorem IsBionomicEquilibrium.rent_eq_zero {p₁ p₂ c₁ c₂ x y E₁ E₂ : ℝ}
    (h : P.IsBionomicEquilibrium p₁ p₂ c₁ c₂ x y E₁ E₂) (h₁ : 0 ≤ (p₁ * P.q₁ * x - c₁) * E₁)
    (h₂ : 0 ≤ (p₂ * P.q₂ * y - c₂) * E₂) :
    (p₁ * P.q₁ * x - c₁) * E₁ = 0 ∧ (p₂ * P.q₂ * y - c₂) * E₂ = 0 := by
  have hsum := (P.isBionomicEquilibrium_iff.mp h).2.2
  constructor <;> linarith

/-- **The prey level at a bionomic equilibrium with the prey fishery operating.** At a bionomic
equilibrium $(x, y, E_1, E_2)$ with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort and
catchabilities $q_1, q_2$, at which neither fishery makes a loss, if the prey fishery operates,
$E_1 \ne 0$, and $p_1q_1 \ne 0$, then $x = c_1/(p_1q_1)$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 6, Cases I and IV, pp. 7–8)
(not read; unverified)][haque2017harvested]. -/
theorem IsBionomicEquilibrium.prey_eq {p₁ p₂ c₁ c₂ x y E₁ E₂ : ℝ}
    (h : P.IsBionomicEquilibrium p₁ p₂ c₁ c₂ x y E₁ E₂) (h₁ : 0 ≤ (p₁ * P.q₁ * x - c₁) * E₁)
    (h₂ : 0 ≤ (p₂ * P.q₂ * y - c₂) * E₂) (hE₁ : E₁ ≠ 0) (hpq : p₁ * P.q₁ ≠ 0) :
    x = c₁ / (p₁ * P.q₁) := by
  have := (mul_eq_zero.mp (h.rent_eq_zero P h₁ h₂).1).resolve_right hE₁
  rw [eq_div_iff hpq]
  linear_combination this

/-- **The predator level at a bionomic equilibrium with the predator fishery operating.** At a
bionomic equilibrium $(x, y, E_1, E_2)$ with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort
and catchabilities $q_1, q_2$, at which neither fishery makes a loss, if the predator fishery
operates, $E_2 \ne 0$, and $p_2q_2 \ne 0$, then $y = c_2/(p_2q_2)$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 6, Case IV, p. 8) (not read; unverified)][haque2017harvested]. -/
theorem IsBionomicEquilibrium.predator_eq {p₁ p₂ c₁ c₂ x y E₁ E₂ : ℝ}
    (h : P.IsBionomicEquilibrium p₁ p₂ c₁ c₂ x y E₁ E₂) (h₁ : 0 ≤ (p₁ * P.q₁ * x - c₁) * E₁)
    (h₂ : 0 ≤ (p₂ * P.q₂ * y - c₂) * E₂) (hE₂ : E₂ ≠ 0) (hpq : p₂ * P.q₂ ≠ 0) :
    y = c₂ / (p₂ * P.q₂) := by
  have := (mul_eq_zero.mp (h.rent_eq_zero P h₁ h₂).2).resolve_right hE₂
  rw [eq_div_iff hpq]
  linear_combination this

/-- **A prey fishery whose cost exceeds its revenue is closed.** At a bionomic equilibrium
$(x, y, E_1, E_2)$ with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort and catchabilities
$q_1, q_2$, at which neither fishery makes a loss, if the prey cost per unit effort exceeds the
prey revenue per unit effort, $c_1 > p_1q_1x$, then $E_1 = 0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 6, Cases II and III, pp. 7–8)
(not read; unverified)][haque2017harvested]. -/
theorem IsBionomicEquilibrium.prey_effort_eq_zero {p₁ p₂ c₁ c₂ x y E₁ E₂ : ℝ}
    (h : P.IsBionomicEquilibrium p₁ p₂ c₁ c₂ x y E₁ E₂) (h₁ : 0 ≤ (p₁ * P.q₁ * x - c₁) * E₁)
    (h₂ : 0 ≤ (p₂ * P.q₂ * y - c₂) * E₂) (hc : p₁ * P.q₁ * x < c₁) : E₁ = 0 :=
  (mul_eq_zero.mp (h.rent_eq_zero P h₁ h₂).1).resolve_left (by linarith)

/-- **A predator fishery whose cost exceeds its revenue is closed.** At a bionomic equilibrium
$(x, y, E_1, E_2)$ with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort and catchabilities
$q_1, q_2$, at which neither fishery makes a loss, if the predator cost per unit effort exceeds the
predator revenue per unit effort, $c_2 > p_2q_2y$, then $E_2 = 0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 6, Cases I and III, pp. 7–8)
(not read; unverified)][haque2017harvested]. -/
theorem IsBionomicEquilibrium.predator_effort_eq_zero {p₁ p₂ c₁ c₂ x y E₁ E₂ : ℝ}
    (h : P.IsBionomicEquilibrium p₁ p₂ c₁ c₂ x y E₁ E₂) (h₁ : 0 ≤ (p₁ * P.q₁ * x - c₁) * E₁)
    (h₂ : 0 ≤ (p₂ * P.q₂ * y - c₂) * E₂) (hc : p₂ * P.q₂ * y < c₂) : E₂ = 0 :=
  (mul_eq_zero.mp (h.rent_eq_zero P h₁ h₂).2).resolve_left (by linarith)

/-! ### Optimal harvesting -/

/-- **Hamiltonian of the optimal harvesting problem.** For the harvested predator–prey model with
refuge, prices $p_1, p_2$, costs $c_1, c_2$ per unit effort, catchabilities $q_1, q_2$, discount
rate $\delta$, time $t$, densities $x, y$, harvesting efforts $E_1, E_2$ and adjoint variables
$\lambda_1, \lambda_2$, the Hamiltonian
$H = e^{-\delta t}[(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2] + \lambda_1F_1 + \lambda_2F_2$ for the
present value $\int_0^\infty e^{-\delta t}[(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2]\,dt$ of the
revenue, where $F_1 = rx(1 - x/k) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x$ and
$F_2 = \frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y$ are the growth rates of the prey and
the predators at $(x, y)$, for the growth rate $r$, carrying capacity $k$, attack rate $p$, refuge
coefficient $m$, handling parameter $a$, conversion efficiency $e$ and death rate $d$ of the
model, with a quotient by $1 + ax(1 - my) = 0$ read as $0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, (7.1) and the Hamiltonian, p. 8)
(not read; unverified)][haque2017harvested]. -/
noncomputable def hamiltonian (p₁ p₂ c₁ c₂ δ t x y E₁ E₂ ℓ₁ ℓ₂ : ℝ) : ℝ :=
  exp (-δ * t) * P.netRevenue p₁ p₂ c₁ c₂ E₁ E₂ x y + ℓ₁ * P.preyRate E₁ x y +
    ℓ₂ * P.predatorRate E₂ x y

/-- **The Hamiltonian is affine in the efforts.** For the Hamiltonian $H$ of the optimal harvesting
problem with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort, catchabilities $q_1, q_2$,
discount rate $\delta$, time $t$, densities $x, y$ and adjoint variables $\lambda_1, \lambda_2$,
and any two pairs of efforts $(E_1, E_2)$ and $(F_1, F_2)$:
$H(F_1, F_2) - H(E_1, E_2) = s_1(F_1 - E_1) + s_2(F_2 - E_2)$, with the switching functions
$s_1 = e^{-\delta t}(p_1q_1x - c_1) - \lambda_1q_1x$ and
$s_2 = e^{-\delta t}(p_2q_2y - c_2) - \lambda_2q_2y$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, p. 8) (not read; unverified)][haque2017harvested]. -/
theorem hamiltonian_sub_hamiltonian (p₁ p₂ c₁ c₂ δ t x y E₁ E₂ F₁ F₂ ℓ₁ ℓ₂ : ℝ) :
    P.hamiltonian p₁ p₂ c₁ c₂ δ t x y F₁ F₂ ℓ₁ ℓ₂ - P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E₁ E₂ ℓ₁ ℓ₂ =
      (exp (-δ * t) * (p₁ * P.q₁ * x - c₁) - ℓ₁ * (P.q₁ * x)) * (F₁ - E₁) +
        (exp (-δ * t) * (p₂ * P.q₂ * y - c₂) - ℓ₂ * (P.q₂ * y)) * (F₂ - E₂) := by
  unfold hamiltonian netRevenue preyRate predatorRate
  ring

/-- **Derivative of the Hamiltonian in the prey effort.** The derivative in the prey effort $E_1$ of
the Hamiltonian $H$ of the optimal harvesting problem, with prey price $p_1$, prey cost $c_1$ per
unit effort, prey catchability $q_1$, discount rate $\delta$, time $t$, prey density $x$ and adjoint
variable $\lambda_1$, is the prey switching function $e^{-\delta t}(p_1q_1x - c_1) - \lambda_1q_1x$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, p. 8) (not read; unverified)][haque2017harvested]. -/
theorem hasDerivAt_hamiltonian_prey_effort (p₁ p₂ c₁ c₂ δ t x y E₁ E₂ ℓ₁ ℓ₂ : ℝ) :
    HasDerivAt (fun E => P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E E₂ ℓ₁ ℓ₂)
      (exp (-δ * t) * (p₁ * P.q₁ * x - c₁) - ℓ₁ * (P.q₁ * x)) E₁ := by
  have hlin : (fun E => P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E E₂ ℓ₁ ℓ₂) = fun E =>
      (exp (-δ * t) * (p₁ * P.q₁ * x - c₁) - ℓ₁ * (P.q₁ * x)) * E +
        P.hamiltonian p₁ p₂ c₁ c₂ δ t x y 0 E₂ ℓ₁ ℓ₂ := by
    funext E
    unfold hamiltonian netRevenue preyRate
    ring
  rw [hlin]
  simpa using ((hasDerivAt_id E₁).const_mul
    (exp (-δ * t) * (p₁ * P.q₁ * x - c₁) - ℓ₁ * (P.q₁ * x))).add_const
    (P.hamiltonian p₁ p₂ c₁ c₂ δ t x y 0 E₂ ℓ₁ ℓ₂)

/-- **Derivative of the Hamiltonian in the predator effort.** The derivative in the predator effort
$E_2$ of the Hamiltonian $H$ of the optimal harvesting problem, with predator price $p_2$, predator
cost $c_2$ per unit effort, predator catchability $q_2$, discount rate $\delta$, time $t$, predator
density $y$ and adjoint variable $\lambda_2$, is the predator switching function
$e^{-\delta t}(p_2q_2y - c_2) - \lambda_2q_2y$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, p. 8) (not read; unverified)][haque2017harvested]. -/
theorem hasDerivAt_hamiltonian_predator_effort (p₁ p₂ c₁ c₂ δ t x y E₁ E₂ ℓ₁ ℓ₂ : ℝ) :
    HasDerivAt (fun E => P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E₁ E ℓ₁ ℓ₂)
      (exp (-δ * t) * (p₂ * P.q₂ * y - c₂) - ℓ₂ * (P.q₂ * y)) E₂ := by
  have hlin : (fun E => P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E₁ E ℓ₁ ℓ₂) = fun E =>
      (exp (-δ * t) * (p₂ * P.q₂ * y - c₂) - ℓ₂ * (P.q₂ * y)) * E +
        P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E₁ 0 ℓ₁ ℓ₂ := by
    funext E
    unfold hamiltonian netRevenue predatorRate
    ring
  rw [hlin]
  simpa using ((hasDerivAt_id E₂).const_mul
    (exp (-δ * t) * (p₂ * P.q₂ * y - c₂) - ℓ₂ * (P.q₂ * y))).add_const
    (P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E₁ 0 ℓ₁ ℓ₂)

/-- **Shadow price of the prey on a singular arc.** For prey price $p_1$, prey cost $c_1$ per unit
effort, prey catchability $q_1$, discount rate $\delta$, time $t$, prey density $x$ with
$q_1x \ne 0$ and adjoint variable $\lambda_1$, the prey switching function
$e^{-\delta t}(p_1q_1x - c_1) - \lambda_1q_1x$, the derivative of the Hamiltonian in the prey
effort, vanishes if and only if $e^{\delta t}\lambda_1 = p_1 - c_1/(q_1x)$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, (7.2), p. 8) (not read; unverified)][haque2017harvested]; the
converse is derived here. -/
theorem singular_prey_iff {p₁ c₁ δ t x ℓ₁ : ℝ} (hqx : P.q₁ * x ≠ 0) :
    exp (-δ * t) * (p₁ * P.q₁ * x - c₁) - ℓ₁ * (P.q₁ * x) = 0 ↔
      exp (δ * t) * ℓ₁ = p₁ - c₁ / (P.q₁ * x) := by
  have hexp : exp (δ * t) * exp (-δ * t) = 1 := by rw [← exp_add]; simp
  have hexp' : exp (-δ * t) * exp (δ * t) = 1 := by rw [mul_comm]; exact hexp
  constructor
  · intro hs
    have key : exp (δ * t) * ℓ₁ * (P.q₁ * x) = p₁ * P.q₁ * x - c₁ := by
      linear_combination (-exp (δ * t)) * hs + (p₁ * P.q₁ * x - c₁) * hexp
    have hc : c₁ / (P.q₁ * x) = p₁ - exp (δ * t) * ℓ₁ := by
      rw [div_eq_iff hqx]
      linear_combination key
    rw [hc]
    ring
  · intro hs
    have key : exp (δ * t) * ℓ₁ * (P.q₁ * x) = p₁ * P.q₁ * x - c₁ := by
      rw [hs, sub_mul, div_mul_cancel₀ _ hqx]
      ring
    linear_combination (-exp (-δ * t)) * key + ℓ₁ * (P.q₁ * x) * hexp'

/-- **Shadow price of the predator on a singular arc.** For predator price $p_2$, predator cost
$c_2$ per unit effort, predator catchability $q_2$, discount rate $\delta$, time $t$, predator
density $y$ with $q_2y \ne 0$ and adjoint variable $\lambda_2$, the predator switching function
$e^{-\delta t}(p_2q_2y - c_2) - \lambda_2q_2y$, the derivative of the Hamiltonian in the predator
effort, vanishes if and only if $e^{\delta t}\lambda_2 = p_2 - c_2/(q_2y)$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, (7.2), p. 8) (not read; unverified)][haque2017harvested]; the
converse is derived here. -/
theorem singular_predator_iff {p₂ c₂ δ t y ℓ₂ : ℝ} (hqy : P.q₂ * y ≠ 0) :
    exp (-δ * t) * (p₂ * P.q₂ * y - c₂) - ℓ₂ * (P.q₂ * y) = 0 ↔
      exp (δ * t) * ℓ₂ = p₂ - c₂ / (P.q₂ * y) := by
  have hexp : exp (δ * t) * exp (-δ * t) = 1 := by rw [← exp_add]; simp
  have hexp' : exp (-δ * t) * exp (δ * t) = 1 := by rw [mul_comm]; exact hexp
  constructor
  · intro hs
    have key : exp (δ * t) * ℓ₂ * (P.q₂ * y) = p₂ * P.q₂ * y - c₂ := by
      linear_combination (-exp (δ * t)) * hs + (p₂ * P.q₂ * y - c₂) * hexp
    have hc : c₂ / (P.q₂ * y) = p₂ - exp (δ * t) * ℓ₂ := by
      rw [div_eq_iff hqy]
      linear_combination key
    rw [hc]
    ring
  · intro hs
    have key : exp (δ * t) * ℓ₂ * (P.q₂ * y) = p₂ * P.q₂ * y - c₂ := by
      rw [hs, sub_mul, div_mul_cancel₀ _ hqy]
      ring
    linear_combination (-exp (-δ * t)) * key + ℓ₂ * (P.q₂ * y) * hexp'

/-- **User cost equals marginal profit on a singular arc.** For prey price $p_1$, prey cost $c_1$
per unit effort, prey catchability $q_1$, discount rate $\delta$, time $t$, prey density $x$ and
adjoint variable $\lambda_1$, and with $\pi_x = (p_1q_1x - c_1)E_1$ the net revenue of the prey
fishery at prey effort $E_1$, the prey switching function
$e^{-\delta t}(p_1q_1x - c_1) - \lambda_1q_1x$ vanishes if and only if the user cost per unit effort
$\lambda_1q_1xe^{\delta t}$ equals the marginal profit $\partial\pi_x/\partial E_1 = p_1q_1x - c_1$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, after (7.2), p. 9)
(not read; unverified)][haque2017harvested]; the converse is derived here. -/
theorem singular_prey_iff_userCost {p₁ c₁ δ t x ℓ₁ : ℝ} :
    exp (-δ * t) * (p₁ * P.q₁ * x - c₁) - ℓ₁ * (P.q₁ * x) = 0 ↔
      ℓ₁ * P.q₁ * x * exp (δ * t) = p₁ * P.q₁ * x - c₁ := by
  have hexp : exp (δ * t) * exp (-δ * t) = 1 := by rw [← exp_add]; simp
  have hexp' : exp (-δ * t) * exp (δ * t) = 1 := by rw [mul_comm]; exact hexp
  constructor
  · intro hs
    linear_combination (-exp (δ * t)) * hs + (p₁ * P.q₁ * x - c₁) * hexp
  · intro hs
    linear_combination (-exp (-δ * t)) * hs + ℓ₁ * P.q₁ * x * hexp'

/-- **User cost equals marginal profit on a singular arc, for the predator.** For predator price
$p_2$, predator cost $c_2$ per unit effort, predator catchability $q_2$, discount rate $\delta$,
time $t$, predator density $y$ and adjoint variable $\lambda_2$, and with
$\pi_y = (p_2q_2y - c_2)E_2$ the net revenue of the predator fishery at predator effort $E_2$, the
predator switching function $e^{-\delta t}(p_2q_2y - c_2) - \lambda_2q_2y$ vanishes if and only if
the user cost per unit effort $\lambda_2q_2ye^{\delta t}$ equals the marginal profit
$\partial\pi_y/\partial E_2 = p_2q_2y - c_2$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, after (7.2), p. 9)
(not read; unverified)][haque2017harvested]; the converse is derived here. -/
theorem singular_predator_iff_userCost {p₂ c₂ δ t y ℓ₂ : ℝ} :
    exp (-δ * t) * (p₂ * P.q₂ * y - c₂) - ℓ₂ * (P.q₂ * y) = 0 ↔
      ℓ₂ * P.q₂ * y * exp (δ * t) = p₂ * P.q₂ * y - c₂ := by
  have hexp : exp (δ * t) * exp (-δ * t) = 1 := by rw [← exp_add]; simp
  have hexp' : exp (-δ * t) * exp (δ * t) = 1 := by rw [mul_comm]; exact hexp
  constructor
  · intro hs
    linear_combination (-exp (δ * t)) * hs + (p₂ * P.q₂ * y - c₂) * hexp
  · intro hs
    linear_combination (-exp (-δ * t)) * hs + ℓ₂ * P.q₂ * y * hexp'

/-- **The interior maximum condition of the optimal harvesting problem.** For the harvested
predator–prey model with refuge, prices $p_1, p_2$, costs $c_1, c_2$ per unit effort, discount rate
$\delta$, effort bounds $E_1^{\max}, E_2^{\max}$, and densities $x(t), y(t)$, efforts
$E_1(t), E_2(t)$ and adjoint variables $\lambda_1(t), \lambda_2(t)$ at each time $t$: at every
time $t \ge 0$, $0 < E_1(t) < E_1^{\max}$, $0 < E_2(t) < E_2^{\max}$, and the efforts
$(E_1(t), E_2(t))$ maximise the Hamiltonian $H$ at time $t$, at the densities $(x(t), y(t))$ and
the adjoint variables $(\lambda_1(t), \lambda_2(t))$, over all efforts in
$[0, E_1^{\max}] \times [0, E_2^{\max}]$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, p. 8) (not read; unverified)][haque2017harvested]. -/
def IsInteriorHamiltonianMax (p₁ p₂ c₁ c₂ δ E₁max E₂max : ℝ) (x y E₁ E₂ ℓ₁ ℓ₂ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → E₁ t ∈ Ioo 0 E₁max ∧ E₂ t ∈ Ioo 0 E₂max ∧
    ∀ F₁ ∈ Icc 0 E₁max, ∀ F₂ ∈ Icc 0 E₂max,
      P.hamiltonian p₁ p₂ c₁ c₂ δ t (x t) (y t) F₁ F₂ (ℓ₁ t) (ℓ₂ t) ≤
        P.hamiltonian p₁ p₂ c₁ c₂ δ t (x t) (y t) (E₁ t) (E₂ t) (ℓ₁ t) (ℓ₂ t)

/-- **The interior maximum condition, unfolded.** The interior maximum condition holds exactly when
at every time $t \ge 0$ the efforts lie strictly between $0$ and their bounds and maximise the
Hamiltonian at time $t$ over the effort box.

Source: derived here. -/
theorem isInteriorHamiltonianMax_iff {p₁ p₂ c₁ c₂ δ E₁max E₂max : ℝ} {x y E₁ E₂ ℓ₁ ℓ₂ : ℝ → ℝ} :
    P.IsInteriorHamiltonianMax p₁ p₂ c₁ c₂ δ E₁max E₂max x y E₁ E₂ ℓ₁ ℓ₂ ↔
      ∀ t, 0 ≤ t → E₁ t ∈ Ioo 0 E₁max ∧ E₂ t ∈ Ioo 0 E₂max ∧
        ∀ F₁ ∈ Icc 0 E₁max, ∀ F₂ ∈ Icc 0 E₂max,
          P.hamiltonian p₁ p₂ c₁ c₂ δ t (x t) (y t) F₁ F₂ (ℓ₁ t) (ℓ₂ t) ≤
            P.hamiltonian p₁ p₂ c₁ c₂ δ t (x t) (y t) (E₁ t) (E₂ t) (ℓ₁ t) (ℓ₂ t) := by
  unfold IsInteriorHamiltonianMax; rfl

/-- **Interior maximising efforts are singular.** Under the interior maximum condition of the
optimal harvesting problem, with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort,
catchabilities $q_1, q_2$ and discount rate $\delta$, at every time $t \ge 0$ both derivatives of
the Hamiltonian in the efforts vanish:
$e^{-\delta t}(p_1q_1x(t) - c_1) - \lambda_1(t)q_1x(t) = 0$ and
$e^{-\delta t}(p_2q_2y(t) - c_2) - \lambda_2(t)q_2y(t) = 0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, p. 8) (not read; unverified)][haque2017harvested]; the
deduction from the maximum condition is derived here. -/
theorem IsInteriorHamiltonianMax.switching_eq_zero {p₁ p₂ c₁ c₂ δ E₁max E₂max : ℝ}
    {x y E₁ E₂ ℓ₁ ℓ₂ : ℝ → ℝ}
    (h : P.IsInteriorHamiltonianMax p₁ p₂ c₁ c₂ δ E₁max E₂max x y E₁ E₂ ℓ₁ ℓ₂) {t : ℝ}
    (ht : 0 ≤ t) :
    exp (-δ * t) * (p₁ * P.q₁ * x t - c₁) - ℓ₁ t * (P.q₁ * x t) = 0 ∧
      exp (-δ * t) * (p₂ * P.q₂ * y t - c₂) - ℓ₂ t * (P.q₂ * y t) = 0 := by
  obtain ⟨h₁, h₂, hmax⟩ := P.isInteriorHamiltonianMax_iff.mp h t ht
  -- Each effort is an interior local maximum of the Hamiltonian in that effort.
  refine ⟨IsLocalMax.hasDerivAt_eq_zero ?_ (P.hasDerivAt_hamiltonian_prey_effort p₁ p₂ c₁ c₂ δ t
    (x t) (y t) (E₁ t) (E₂ t) (ℓ₁ t) (ℓ₂ t)), IsLocalMax.hasDerivAt_eq_zero ?_
    (P.hasDerivAt_hamiltonian_predator_effort p₁ p₂ c₁ c₂ δ t (x t) (y t) (E₁ t) (E₂ t) (ℓ₁ t)
      (ℓ₂ t))⟩
  · filter_upwards [Icc_mem_nhds h₁.1 h₁.2] with F hF
    exact hmax F hF (E₂ t) (Ioo_subset_Icc_self h₂)
  · filter_upwards [Icc_mem_nhds h₂.1 h₂.2] with F hF
    exact hmax (E₁ t) (Ioo_subset_Icc_self h₁) F hF

/-- **Shadow prices of interior maximising efforts.** Under the interior maximum condition of the
optimal harvesting problem, with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort,
catchabilities $q_1, q_2$ and discount rate $\delta$, at every time $t \ge 0$ with
$q_1x(t) \ne 0$ and $q_2y(t) \ne 0$:
$e^{\delta t}\lambda_1(t) = p_1 - c_1/(q_1x(t))$ and
$e^{\delta t}\lambda_2(t) = p_2 - c_2/(q_2y(t))$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, (7.2), p. 8) (not read; unverified)][haque2017harvested]. -/
theorem IsInteriorHamiltonianMax.shadowPrice_eq {p₁ p₂ c₁ c₂ δ E₁max E₂max : ℝ}
    {x y E₁ E₂ ℓ₁ ℓ₂ : ℝ → ℝ}
    (h : P.IsInteriorHamiltonianMax p₁ p₂ c₁ c₂ δ E₁max E₂max x y E₁ E₂ ℓ₁ ℓ₂) {t : ℝ}
    (ht : 0 ≤ t) (hx : P.q₁ * x t ≠ 0) (hy : P.q₂ * y t ≠ 0) :
    exp (δ * t) * ℓ₁ t = p₁ - c₁ / (P.q₁ * x t) ∧
      exp (δ * t) * ℓ₂ t = p₂ - c₂ / (P.q₂ * y t) :=
  ⟨(P.singular_prey_iff hx).mp (h.switching_eq_zero P ht).1,
    (P.singular_predator_iff hy).mp (h.switching_eq_zero P ht).2⟩

/-- **Constant shadow prices at a steady state.** Under the interior maximum condition of the
optimal harvesting problem, with prices $p_1, p_2$, costs $c_1, c_2$ per unit effort,
catchabilities $q_1, q_2$ and discount rate $\delta$, if the densities stay at $x(t) = x^*$ and
$y(t) = y^*$ for all $t \ge 0$, with $q_1x^* \ne 0$ and $q_2y^* \ne 0$, then for every $t \ge 0$,
$e^{\delta t}\lambda_1(t) = p_1 - c_1/(q_1x^*)$ and
$e^{\delta t}\lambda_2(t) = p_2 - c_2/(q_2y^*)$: the shadow prices do not vary with time $t \ge 0$.

Source: [M. M. Haque and S. Sarwardi, *Dynamics of a harvested prey-predator model with prey refuge
depended on both species* (Section 7, after (7.2), p. 9)
(not read; unverified)][haque2017harvested]. -/
theorem IsInteriorHamiltonianMax.shadowPrice_eq_of_steady {p₁ p₂ c₁ c₂ δ E₁max E₂max : ℝ}
    {x y E₁ E₂ ℓ₁ ℓ₂ : ℝ → ℝ}
    (h : P.IsInteriorHamiltonianMax p₁ p₂ c₁ c₂ δ E₁max E₂max x y E₁ E₂ ℓ₁ ℓ₂) {xs ys : ℝ}
    (hxs : ∀ t, 0 ≤ t → x t = xs) (hys : ∀ t, 0 ≤ t → y t = ys) (hx : P.q₁ * xs ≠ 0)
    (hy : P.q₂ * ys ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    exp (δ * t) * ℓ₁ t = p₁ - c₁ / (P.q₁ * xs) ∧ exp (δ * t) * ℓ₂ t = p₂ - c₂ / (P.q₂ * ys) := by
  have := h.shadowPrice_eq P ht (by rwa [hxs t ht]) (by rwa [hys t ht])
  rwa [hxs t ht, hys t ht] at this

-- Unfolds `zeta`.
theorem zeta_def (E₂ : ℝ) : P.zeta E₂ = P.d + P.q₂ * E₂ := by
  unfold zeta; rfl

-- Unfolds `kappa`.
theorem kappa_def (E₁ E₂ : ℝ) :
    P.kappa E₁ E₂ = P.k * (P.r + P.zeta E₂ - P.q₁ * E₁) ^ 2 / (4 * P.r) := by
  unfold kappa; rfl

-- Unfolds `netRevenue`.
theorem netRevenue_def (p₁ p₂ c₁ c₂ E₁ E₂ x y : ℝ) : P.netRevenue p₁ p₂ c₁ c₂ E₁ E₂ x y =
    (p₁ * P.q₁ * x - c₁) * E₁ + (p₂ * P.q₂ * y - c₂) * E₂ := by
  unfold netRevenue; rfl

-- Unfolds `hamiltonian`.
theorem hamiltonian_def (p₁ p₂ c₁ c₂ δ t x y E₁ E₂ ℓ₁ ℓ₂ : ℝ) :
    P.hamiltonian p₁ p₂ c₁ c₂ δ t x y E₁ E₂ ℓ₁ ℓ₂ =
      exp (-δ * t) * P.netRevenue p₁ p₂ c₁ c₂ E₁ E₂ x y + ℓ₁ * P.preyRate E₁ x y +
        ℓ₂ * P.predatorRate E₂ x y := by
  unfold hamiltonian; rfl

end Params

end Domains.Biology.Dynamics.HarvestedPredatorPreyRefuge
