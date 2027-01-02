/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Within-vector predator–prey model of dengue

The within-vector model of dengue in which the susceptible vectors are the prey and the pathogen is
the predator: a Rosenzweig–MacArthur system with a saturating functional response.

## Main results

* `not_isVectorFreeEquilibrium`: for a positive pathogen inactivation rate and any values of the
  other parameters, the model has no vector-free equilibrium, that is, no equilibrium without
  vectors and with a nonzero pathogen population.
* `not_isVectorFreeEquilibrium_of_pos`: for a positive vector competence and a positive pathogen
  inactivation rate, the model has no vector-free equilibrium with positive pathogen.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.DengueWithinVectorPredatorPrey

/-- **Parameters of the within-vector predator–prey model of dengue.** The seven parameters of the
model: the vector competence $v_c$, the vector growth rate $\mu_v$, the carrying capacity $K$, the
attack rate $\beta_v$, the handling time $E_p$, the conversion efficiency $\alpha$ and the pathogen
inactivation rate $\delta$. No sign conditions are imposed here; results state the ones they use.

When $v_c\mu_v$, $v_cK$, $\beta_v v_c$, $E_p$, $\alpha$ and $\delta$ are positive, the two rates of
the model at $(S_v, P)$ are the components of the Rosenzweig–MacArthur vector field
`Domains.Biology.Ecology.RosenzweigMacArthur.Params.field` at $(S_v, P)$ with the prey growth rate
$\gamma = v_c\mu_v$, the carrying capacity $v_cK$, the maximal predation rate $m = \alpha/E_p$, the
half-saturation constant $a = 1/(\beta_v v_c E_p)$, the yield $y = \alpha$ and the predator death
rate $D_0 = \delta$. The page's parametrization is kept because it allows $E_p = 0$ and imposes no
positivity beyond $v_c > 0$ and $\delta > 0$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/within-vector-pathogen-dynamics-and-vector-competence/`
`nonexistence-of-a-vector-free-equilibrium.md`, which credits [P. Chathurangika, T. Peiris,
L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease Persistence: A Predator Prey
Approach to Dengue* (model (2a)–(2b), Theorem 3.2)][chathurangika2026vector] (not read; unverified).
-/
structure Parameters where
  /-- The vector competence $v_c$. -/
  vc : ℝ
  /-- The vector growth rate $\mu_v$. -/
  μv : ℝ
  /-- The carrying capacity $K$. -/
  K : ℝ
  /-- The attack rate $\beta_v$. -/
  βv : ℝ
  /-- The handling time $E_p$. -/
  Ep : ℝ
  /-- The conversion efficiency $\alpha$. -/
  α : ℝ
  /-- The pathogen inactivation rate $\delta$. -/
  δ : ℝ

/-- **Rate of change of the susceptible vectors.** For parameters $p$, a susceptible vector
population $S_v$ and a pathogen population $P$, the rate of change of $S_v$ is

$$v_c\mu_vS_v\Big(1-\frac{S_v}{v_cK}\Big)-\frac{\beta_vv_cS_vP}{1+\beta_vv_cE_pS_v}.$$

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the
page's formula only where that formula is undefined, at $v_cK = 0$ or
$1 + \beta_v v_c E_p S_v = 0$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/within-vector-pathogen-dynamics-and-vector-competence/`
`nonexistence-of-a-vector-free-equilibrium.md`, which credits [P. Chathurangika, T. Peiris,
L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease Persistence: A Predator Prey
Approach to Dengue* (model (2a)–(2b), Theorem 3.2)][chathurangika2026vector] (not read; unverified).
-/
noncomputable def susceptibleRate (p : Parameters) (S P : ℝ) : ℝ :=
  p.vc * p.μv * S * (1 - S / (p.vc * p.K)) - p.βv * p.vc * S * P / (1 + p.βv * p.vc * p.Ep * S)

/-- **Rate of change of the pathogen.** For parameters $p$, a susceptible vector population $S_v$
and a pathogen population $P$, the rate of change of $P$ is

$$\frac{\alpha\beta_vv_cS_vP}{1+\beta_vv_cE_pS_v}-\delta P.$$

Reading a quotient whose denominator vanishes as $0$ is introduced here; it differs from the
page's formula only where that formula is undefined, at $1 + \beta_v v_c E_p S_v = 0$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/within-vector-pathogen-dynamics-and-vector-competence/`
`nonexistence-of-a-vector-free-equilibrium.md`, which credits [P. Chathurangika, T. Peiris,
L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease Persistence: A Predator Prey
Approach to Dengue* (model (2a)–(2b), Theorem 3.2)][chathurangika2026vector] (not read; unverified).
-/
noncomputable def pathogenRate (p : Parameters) (S P : ℝ) : ℝ :=
  p.α * p.βv * p.vc * S * P / (1 + p.βv * p.vc * p.Ep * S) - p.δ * P

/-- **Equilibrium of the within-vector dengue model.** For parameters $p$, a point $(S_v^*, P^*)$
is an equilibrium when the rates of change of the susceptible vectors and of the pathogen both
vanish there.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/within-vector-pathogen-dynamics-and-vector-competence/`
`nonexistence-of-a-vector-free-equilibrium.md`, which credits [P. Chathurangika, T. Peiris,
L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease Persistence: A Predator Prey
Approach to Dengue* (model (2a)–(2b), Theorem 3.2)][chathurangika2026vector] (not read; unverified).
-/
def IsEquilibrium (p : Parameters) (S P : ℝ) : Prop :=
  susceptibleRate p S P = 0 ∧ pathogenRate p S P = 0

/-- **Vector-free equilibrium of the within-vector dengue model.** For parameters $p$, a point
$(S_v^*, P^*)$ is a vector-free equilibrium when it is an equilibrium with $S_v^* = 0$ and
$P^* \ne 0$: the vectors are absent and the pathogen is present.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/within-vector-pathogen-dynamics-and-vector-competence/`
`nonexistence-of-a-vector-free-equilibrium.md`, which credits [P. Chathurangika, T. Peiris,
L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease Persistence: A Predator Prey
Approach to Dengue* (model (2a)–(2b), Theorem 3.2)][chathurangika2026vector] (not read; unverified).
-/
def IsVectorFreeEquilibrium (p : Parameters) (S P : ℝ) : Prop :=
  IsEquilibrium p S P ∧ S = 0 ∧ P ≠ 0

/-- **No vector-free equilibrium, for every vector competence.** For parameters with pathogen
inactivation rate $\delta > 0$ and any real values of the other six parameters, $v_c$ included, the
within-vector predator–prey model of dengue has no vector-free equilibrium: no point
$(S_v^*, P^*)$ with $S_v^* = 0$ and $P^* \ne 0$ is an equilibrium.

Source: Derived here from the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/within-vector-pathogen-dynamics-and-vector-competence/`
`nonexistence-of-a-vector-free-equilibrium.md`, which credits [P. Chathurangika, T. Peiris,
L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease Persistence: A Predator Prey
Approach to Dengue* (model (2a)–(2b), Theorem 3.2)][chathurangika2026vector] (not read; unverified).
-/
theorem not_isVectorFreeEquilibrium (p : Parameters) (hδ : 0 < p.δ) (S P : ℝ) :
    ¬ IsVectorFreeEquilibrium p S P := by
  -- Without vectors the pathogen equation reduces to `P' = -δ P`, which vanishes only at `P = 0`.
  rintro ⟨⟨-, h⟩, rfl, hP⟩
  simp only [pathogenRate, mul_zero, zero_mul, zero_div, zero_sub, neg_eq_zero] at h
  exact hP ((mul_eq_zero.mp h).resolve_left hδ.ne')

/-- **Nonexistence of a vector-free equilibrium.** For parameters with vector competence
$v_c > 0$ and pathogen inactivation rate $\delta > 0$, the within-vector predator–prey model of
dengue has no vector-free equilibrium with positive pathogen: no point $(S_v^*, P^*)$ with
$S_v^* = 0$ and $P^* > 0$ is an equilibrium.

The hypotheses $v_c > 0$ and $P^* > 0$ are the page's; the proof does not need them, as the
conclusion holds for every $v_c$ and every $P^* \ne 0$ (`not_isVectorFreeEquilibrium`).

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`deterministic-transmission-models/within-vector-pathogen-dynamics-and-vector-competence/`
`nonexistence-of-a-vector-free-equilibrium.md`, which credits [P. Chathurangika, T. Peiris,
L. S. Premadasa and S. S. N. Perera, *Vector Traits Shape Disease Persistence: A Predator Prey
Approach to Dengue* (model (2a)–(2b), Theorem 3.2)][chathurangika2026vector] (not read; unverified).
-/
theorem not_isVectorFreeEquilibrium_of_pos (p : Parameters) (_hvc : 0 < p.vc) (hδ : 0 < p.δ)
    (S P : ℝ) (_hP : 0 < P) : ¬ IsVectorFreeEquilibrium p S P :=
  not_isVectorFreeEquilibrium p hδ S P

end Domains.Biology.Epidemiology.DengueWithinVectorPredatorPrey
