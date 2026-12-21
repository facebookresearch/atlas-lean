/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal

The aquatic stages $L$ and adult females $A$ of a mosquito population with carrying capacity $K$
follow

$$L' = rbA\Big(1 - \frac{L}{K}\Big) - (\nu_L + \mu_L)L, \qquad A' = \nu_L L - \mu_v A$$

(`Params`, `IsSolution`), with basic offspring number
$\mathcal N = \nu_L r b/((\nu_L + \mu_L)\mu_v)$ (`offspringNumber`). For a constant $K > 0$ the box
$0 \le L \le K$, $0 \le A \le \nu_L K/\mu_v$ is positively invariant
(`invariant_of_constant_capacity`).

Breeding sites regrow toward $K_{\max}$ at rate $r_K$, and a fraction of them is removed every
$\tau$ days (`Control`, `IsCapacitySolution`). For a constant removed fraction, an explicit
$\tau$-periodic carrying capacity (`periodicCapacity`) solves this impulsive equation and attracts
every solution (`periodic_carrying_capacity`).

The linearization of the mosquito model at $0$ is the same matrix for every carrying capacity, and
for $\mathcal N > 1$ it has an eigenvalue with positive real part (`linearization_at_zero`). The
extinction bound of the source always exceeds $1$ and is about $35.7$ for the page's example with
$\mathcal N = 10$ (`source_extinction_bound`). The persistence threshold increases with the
removed fraction (`persistenceThreshold_strictMonoOn`).

The global stability for a constant carrying capacity and the persistence threshold are stated in
`WantedExt.Biology.Epidemiology.ImpulsiveBreedingSiteRemovalWanted`.
-/

public section

open Filter Topology Set Real MathlibExt.Biology.Dynamics.PlanarStability

namespace Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval

/-- **Parameters of the two-stage mosquito model.** The aquatic stages and the adult females of a
mosquito population are governed by five positive parameters: the sex ratio $r$, the daily egg
output $b$, the maturation rate $\nu_L$ of the aquatic stages, and the mortalities $\mu_L$ of the
aquatic stages and $\mu_v$ of adult females. The positivity of $r$, $b$ and $\nu_L$ is ours.

Source: as defined on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
structure Params where
  /-- The sex ratio $r$. -/
  r : ℝ
  /-- The daily egg output $b$. -/
  b : ℝ
  /-- The maturation rate $\nu_L$ of the aquatic stages. -/
  νL : ℝ
  /-- The mortality $\mu_L$ of the aquatic stages. -/
  μL : ℝ
  /-- The mortality $\mu_v$ of adult females. -/
  μv : ℝ
  /-- The sex ratio is positive. -/
  r_pos : 0 < r
  /-- The daily egg output is positive. -/
  b_pos : 0 < b
  /-- The maturation rate is positive. -/
  νL_pos : 0 < νL
  /-- The mortality of the aquatic stages is positive. -/
  μL_pos : 0 < μL
  /-- The mortality of adult females is positive. -/
  μv_pos : 0 < μv

/-- **Parameters of the periodic removal of breeding sites.** Breeding sites regrow toward the
maximal carrying capacity $K_{\max}$ at rate $r_K$, and a public agent removes a fraction of them
every $\tau$ days. The positivity of $r_K$, $K_{\max}$ and $\tau$ is ours.

Source: as defined on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
structure Control where
  /-- The regrowth rate $r_K$ of breeding sites. -/
  rK : ℝ
  /-- The maximal carrying capacity $K_{\max}$. -/
  Kmax : ℝ
  /-- The period $\tau$ of the removal campaigns. -/
  τ : ℝ
  /-- The regrowth rate is positive. -/
  rK_pos : 0 < rK
  /-- The maximal carrying capacity is positive. -/
  Kmax_pos : 0 < Kmax
  /-- The period is positive. -/
  τ_pos : 0 < τ

/-- **Basic offspring number of the two-stage mosquito model.** For the sex ratio $r$, the daily
egg output $b$, the maturation rate $\nu_L$ and the mortalities $\mu_L$ of the aquatic stages and
$\mu_v$ of adult females, all positive, the basic offspring number is

$$\mathcal N = \frac{\nu_L r b}{(\nu_L + \mu_L)\mu_v}.$$

Source: as defined on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
noncomputable def offspringNumber (p : Params) : ℝ :=
  p.νL * p.r * p.b / ((p.νL + p.μL) * p.μv)

/-- **Solution of the mosquito model with a time-dependent carrying capacity.** Let
$r, b, \nu_L, \mu_L, \mu_v > 0$ be the sex ratio, the daily egg output, the maturation rate and the
mortalities of the aquatic stages and of adult females, and let $K(t)$ be the carrying capacity at
time $t$. A pair of functions $(L, A)$, the aquatic stages and the adult females, is a solution on
$[0, \infty)$ when $K(t) > 0$ for every $t \ge 0$, both functions are continuous on $[0, \infty)$,
and at every $t \ge 0$ they have the right derivatives

$$L'(t) = rbA(t)\Big(1 - \frac{L(t)}{K(t)}\Big) - (\nu_L + \mu_L)L(t), \qquad
A'(t) = \nu_L L(t) - \mu_v A(t).$$

Right derivatives allow a carrying capacity that jumps, as under impulsive breeding-site removal.

Source: as defined on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
structure IsSolution (p : Params) (K L A : ℝ → ℝ) : Prop where
  /-- The carrying capacity is positive. -/
  capacity_pos : ∀ t, 0 ≤ t → 0 < K t
  /-- The aquatic stages are continuous. -/
  continuousOn_aquatic : ContinuousOn L (Ici 0)
  /-- The adult females are continuous. -/
  continuousOn_adult : ContinuousOn A (Ici 0)
  /-- The right derivative of the aquatic stages. -/
  hasDerivWithinAt_aquatic : ∀ t, 0 ≤ t →
    HasDerivWithinAt L (p.r * p.b * A t * (1 - L t / K t) - (p.νL + p.μL) * L t) (Ici t) t
  /-- The right derivative of the adult females. -/
  hasDerivWithinAt_adult : ∀ t, 0 ≤ t →
    HasDerivWithinAt A (p.νL * L t - p.μv * A t) (Ici t) t

/-- **Carrying capacity under impulsive breeding-site removal.** Let $r_K, K_{\max}, \tau > 0$ be
the regrowth rate of breeding sites, the maximal carrying capacity and the period of the removal
campaigns, and let $\gamma_m \in (0, 1)$ be the fraction of breeding sites removed at time $m\tau$,
for $m = 1, 2, \dots$. The carrying capacity follows

$$K' = r_K(K_{\max} - K), \qquad K\big((m\tau)^+\big) = (1 - \gamma_m)K(m\tau),$$

where $K(m\tau)$ on the right is the value just before the removal. A function $K$ solves this
impulsive equation on $[0, \infty)$ when, on every interval $[n\tau, (n + 1)\tau)$ with
$n \ge 0$, it is continuous and has the derivative $r_K(K_{\max} - K(t))$ at every interior point
$t$, and at every pulse time $m\tau$ with $m \ge 1$ it has a limit $\ell$ from the left with
$K(m\tau) = (1 - \gamma_m)\ell$. So $K$ is continuous from the right, and its value at a pulse
time is the value just after the removal.

Source: as defined on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
structure IsCapacitySolution (c : Control) (γ : ℕ → Ioo (0 : ℝ) 1) (K : ℝ → ℝ) : Prop where
  /-- The regrowth equation between removals. -/
  hasDerivAt : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (n * c.τ) ((n + 1) * c.τ) →
    HasDerivAt K (c.rK * (c.Kmax - K t)) t
  /-- Continuity between removals. -/
  continuousOn : ∀ n : ℕ, ContinuousOn K (Ico (n * c.τ) ((n + 1) * c.τ))
  /-- The removal at the pulse times. -/
  pulse : ∀ n : ℕ, ∃ ℓ, Tendsto K (𝓝[<] ((n + 1) * c.τ)) (𝓝 ℓ) ∧
    K ((n + 1) * c.τ) = (1 - (γ (n + 1) : ℝ)) * ℓ

/-- **Periodic carrying capacity.** Let $r_K, K_{\max}, \tau > 0$ be the regrowth rate of breeding
sites, the maximal carrying capacity and the period of the removal campaigns, and let
$\gamma \in (0, 1)$ be the fraction of breeding sites removed at each campaign. The periodic
carrying capacity is

$$K_{per}(t) = \Big(1 - \frac{\gamma e^{-r_K(t - n\tau)}}
{1 - (1 - \gamma)e^{-r_K\tau}}\Big)K_{\max},
\qquad t \in [n\tau, (n + 1)\tau),$$

for every integer $n$.

Source: as defined on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
noncomputable def periodicCapacity (c : Control) (γ : Ioo (0 : ℝ) 1) (t : ℝ) : ℝ :=
  (1 - γ * exp (-c.rK * (c.τ * Int.fract (t / c.τ))) / (1 - (1 - γ) * exp (-c.rK * c.τ))) *
    c.Kmax

/-! ### Positive invariance for a constant carrying capacity -/

-- The aquatic stages stay below a constant carrying capacity (fencing with `K + ε`).
private lemma aquatic_le (p : Params) {K : ℝ} {L A : ℝ → ℝ} (h : IsSolution p (fun _ ↦ K) L A)
    (hLK : L 0 ≤ K) {t : ℝ} (ht : 0 ≤ t) : L t ≤ K := by
  have hK : 0 < K := h.capacity_pos 0 le_rfl
  -- `A` is bounded below on `[0, t]`
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (h.continuousOn_adult.mono Icc_subset_Ici_self)
  set M := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ s ∈ Icc 0 t, -M ≤ A s := fun s hs => by
    have h1 := hM₀ s hs
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (A s), le_max_left M₀ 0]
  have hrb : 0 < p.r * p.b := mul_pos p.r_pos p.b_pos
  have hνμ : 0 < p.νL + p.μL := add_pos p.νL_pos p.μL_pos
  have key : ∀ ε, 0 < ε → ε * (p.r * p.b * M + 1) ≤ (p.νL + p.μL) * K ^ 2 → L t ≤ K + ε := by
    intro ε hε hεM
    refine image_le_of_deriv_right_lt_deriv_boundary (f := L) (a := 0) (b := t)
      (f' := fun s ↦ p.r * p.b * A s * (1 - L s / K) - (p.νL + p.μL) * L s)
      (B := fun _ ↦ K + ε) (B' := fun _ ↦ 0)
      (h.continuousOn_aquatic.mono Icc_subset_Ici_self)
      (fun s hs ↦ h.hasDerivWithinAt_aquatic s hs.1) (by linarith)
      (fun _ ↦ hasDerivAt_const _ _) ?_ ⟨ht, le_rfl⟩
    intro s hs hLs
    have hAs := hM s (Ico_subset_Icc_self hs)
    change p.r * p.b * A s * (1 - L s / K) - (p.νL + p.μL) * L s < 0
    rw [hLs]
    have hq : p.r * p.b * A s * (1 - (K + ε) / K) - (p.νL + p.μL) * (K + ε) =
        (p.r * p.b * ε * (-A s) - (p.νL + p.μL) * (K + ε) * K) / K := by
      field_simp
      ring
    rw [hq]
    refine div_neg_of_neg_of_pos ?_ hK
    have h1 : p.r * p.b * ε * (-A s) ≤ p.r * p.b * ε * M :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hrb hε).le
    have h2 : 0 < (p.νL + p.μL) * ε * K := by positivity
    nlinarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set ε₀ := (p.νL + p.μL) * K ^ 2 / (p.r * p.b * M + 1) with hε₀
  have hden : 0 < p.r * p.b * M + 1 := by positivity
  have hε₀pos : 0 < ε₀ := by positivity
  have hmin : 0 < min ε ε₀ := lt_min hε hε₀pos
  have h1 : min ε ε₀ * (p.r * p.b * M + 1) ≤ (p.νL + p.μL) * K ^ 2 := by
    rw [← le_div_iff₀ hden]
    exact min_le_right _ _
  linarith [key _ hmin h1, min_le_left ε ε₀]

-- The adult females stay below `ν_L K / μ_v` (fencing with `ν_L K / μ_v + ε`).
private lemma adult_le (p : Params) {K : ℝ} {L A : ℝ → ℝ} (h : IsSolution p (fun _ ↦ K) L A)
    (hL : ∀ s, 0 ≤ s → L s ≤ K) (hAK : A 0 ≤ p.νL / p.μv * K) {t : ℝ} (ht : 0 ≤ t) :
    A t ≤ p.νL / p.μv * K := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine image_le_of_deriv_right_lt_deriv_boundary (f := A) (a := 0) (b := t)
    (f' := fun s ↦ p.νL * L s - p.μv * A s) (B := fun _ ↦ p.νL / p.μv * K + ε)
    (B' := fun _ ↦ 0) (h.continuousOn_adult.mono Icc_subset_Ici_self)
    (fun s hs ↦ h.hasDerivWithinAt_adult s hs.1) (by linarith)
    (fun _ ↦ hasDerivAt_const _ _) ?_ ⟨ht, le_rfl⟩
  intro s hs hAs
  rw [hAs]
  have hμ := p.μv_pos
  have hLs := hL s hs.1
  have h1 : p.μv * (p.νL / p.μv * K + ε) = p.νL * K + p.μv * ε := by
    field_simp
  have h2 : p.νL * L s ≤ p.νL * K := mul_le_mul_of_nonneg_left hLs p.νL_pos.le
  nlinarith [mul_pos hμ hε]

-- Nonnegativity: the shifted functions `L + ε e^{β t}` and `A + ε e^{β t}` stay positive.
private lemma nonneg_of_le (p : Params) {K : ℝ} {L A : ℝ → ℝ} (h : IsSolution p (fun _ ↦ K) L A)
    (hL : ∀ s, 0 ≤ s → L s ≤ K) (hL0 : 0 ≤ L 0) (hA0 : 0 ≤ A 0) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ L T ∧ 0 ≤ A T := by
  have hK : 0 < K := h.capacity_pos 0 le_rfl
  have hrb : 0 < p.r * p.b := mul_pos p.r_pos p.b_pos
  have hνμ : 0 < p.νL + p.μL := add_pos p.νL_pos p.μL_pos
  set β : ℝ := 2 * (p.r * p.b) + p.νL + 1 with hβ
  have hβpos : 0 < β := by rw [hβ]; linarith [p.νL_pos]
  have key : ∀ ε, 0 < ε → ε * exp (β * T) ≤ K →
      0 < L T + ε * exp (β * T) ∧ 0 < A T + ε * exp (β * T) := by
    intro ε hε hεK
    set e : ℝ → ℝ := fun s ↦ ε * exp (β * s) with he
    have he_le : ∀ s ∈ Icc 0 T, e s ≤ K := fun s hs =>
      le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [hs.2])) hε.le) hεK
    have he_pos : ∀ s, 0 < e s := fun s => mul_pos hε (exp_pos _)
    have he_deriv : ∀ s, HasDerivAt e (β * e s) s := fun s => by
      have h1 := ((hasDerivAt_id s).const_mul β).exp.const_mul ε
      simp only [id, mul_one] at h1
      convert h1 using 1
      simp only [he]
      ring
    set S : Set ℝ := Icc 0 T ∩ ((fun s ↦ L s + e s) ⁻¹' Iic 0 ∪ (fun s ↦ A s + e s) ⁻¹' Iic 0)
      with hS
    have hcont : ContinuousOn e (Icc 0 T) := fun s _ => (he_deriv s).continuousAt.continuousWithinAt
    have hLc : ContinuousOn L (Icc 0 T) := h.continuousOn_aquatic.mono Icc_subset_Ici_self
    have hAc : ContinuousOn A (Icc 0 T) := h.continuousOn_adult.mono Icc_subset_Ici_self
    have hScl : IsClosed S := by
      rw [hS, inter_union_distrib_left]
      exact ((hLc.add hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
        ((hAc.add hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    by_contra hcon
    have hTS : T ∈ S := by
      refine ⟨⟨hT, le_rfl⟩, ?_⟩
      by_cases hP : 0 < L T + e T
      · exact Or.inr (show A T + e T ≤ 0 from not_lt.1 fun hQ => hcon ⟨hP, hQ⟩)
      · exact Or.inl (show L T + e T ≤ 0 from not_lt.1 hP)
    have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set s₀ := sInf S with hs₀
    have hs₀S : s₀ ∈ S := hScl.csInf_mem ⟨T, hTS⟩ hbdd
    have hs₀T : s₀ ∈ Icc 0 T := hs₀S.1
    -- Before `s₀`, both shifted functions are positive.
    have hbefore : ∀ x ∈ Ico 0 s₀, 0 < L x + e x ∧ 0 < A x + e x := by
      intro x hx
      have hxS : x ∉ S := notMem_of_lt_csInf hx.2 hbdd
      have hxI : x ∈ Icc 0 T := ⟨hx.1, hx.2.le.trans hs₀T.2⟩
      by_contra hneg
      apply hxS
      refine ⟨hxI, ?_⟩
      by_cases hP : 0 < L x + e x
      · exact Or.inr (show A x + e x ≤ 0 from not_lt.1 fun hQ => hneg ⟨hP, hQ⟩)
      · exact Or.inl (show L x + e x ≤ 0 from not_lt.1 hP)
    have hsub : Icc 0 s₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hs₀T.2
    -- `(L + e) e^{(ν_L + μ_L) t}` is nondecreasing on `[0, s₀]`.
    have hP : 0 < L s₀ + e s₀ := by
      have hmono := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := s₀)
        (f := fun _ ↦ L 0 + e 0) (f' := fun _ ↦ 0)
        (B := fun s ↦ (L s + e s) * exp ((p.νL + p.μL) * s))
        (B' := fun s ↦ (p.r * p.b * A s * (1 - L s / K) - (p.νL + p.μL) * L s + β * e s) *
          exp ((p.νL + p.μL) * s) + (L s + e s) * (exp ((p.νL + p.μL) * s) * (p.νL + p.μL)))
        continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) (by simp)
        (((hLc.add hcont).mono hsub).mul (Continuous.continuousOn (by fun_prop)))
        (fun x hx => ((h.hasDerivWithinAt_aquatic x hx.1).add
          (he_deriv x).hasDerivWithinAt).mul
          (((hasDerivAt_id x).const_mul (p.νL + p.μL)).exp.hasDerivWithinAt.congr_deriv
            (by simp [mul_comm])))
        ?_ (right_mem_Icc.2 hs₀T.1)
      · have h0 : 0 < L 0 + e 0 := by linarith [he_pos 0]
        have := lt_of_lt_of_le h0 hmono
        exact pos_of_mul_pos_left this (exp_pos _).le
      · intro x hx
        obtain ⟨hPx, hQx⟩ := hbefore x hx
        have hxT : x ∈ Icc 0 T := ⟨hx.1, hx.2.le.trans hs₀T.2⟩
        have hex := he_le x hxT
        have hLx := hL x hx.1
        have hu0 : 0 ≤ 1 - L x / K := by
          rw [sub_nonneg, div_le_one hK]
          exact hLx
        have hu2 : 1 - L x / K ≤ 2 := by
          have : -1 ≤ L x / K := by
            rw [le_div_iff₀ hK]
            linarith
          linarith
        have hprod : 0 ≤ (A x + e x) * (1 - L x / K) := mul_nonneg hQx.le hu0
        have hE := exp_pos ((p.νL + p.μL) * x)
        have h3 : 0 ≤ p.r * p.b * ((A x + e x) * (1 - L x / K)) := mul_nonneg hrb.le hprod
        have h4 : p.r * p.b * (e x * (1 - L x / K)) ≤ p.r * p.b * (e x * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu2 (he_pos x).le) hrb.le
        have h5 : β * e x = 2 * (p.r * p.b) * e x + p.νL * e x + e x := by rw [hβ]; ring
        have h6 : 0 < p.νL * e x := mul_pos p.νL_pos (he_pos x)
        have h7 : 0 < (p.νL + p.μL) * e x := mul_pos hνμ (he_pos x)
        have hcore : 0 ≤ p.r * p.b * A x * (1 - L x / K) - (p.νL + p.μL) * L x + β * e x +
            (L x + e x) * (p.νL + p.μL) := by
          have h8 : p.r * p.b * A x * (1 - L x / K) =
              p.r * p.b * ((A x + e x) * (1 - L x / K)) - p.r * p.b * (e x * (1 - L x / K)) := by
            ring
          have h9 : (L x + e x) * (p.νL + p.μL) = (p.νL + p.μL) * L x + (p.νL + p.μL) * e x := by
            ring
          rw [h8, h9, h5]
          linarith [he_pos x]
        change 0 ≤ (p.r * p.b * A x * (1 - L x / K) - (p.νL + p.μL) * L x + β * e x) *
          exp ((p.νL + p.μL) * x) + (L x + e x) * (exp ((p.νL + p.μL) * x) * (p.νL + p.μL))
        have h10 : (p.r * p.b * A x * (1 - L x / K) - (p.νL + p.μL) * L x + β * e x) *
            exp ((p.νL + p.μL) * x) + (L x + e x) * (exp ((p.νL + p.μL) * x) * (p.νL + p.μL)) =
            (p.r * p.b * A x * (1 - L x / K) - (p.νL + p.μL) * L x + β * e x +
              (L x + e x) * (p.νL + p.μL)) * exp ((p.νL + p.μL) * x) := by ring
        rw [h10]
        exact mul_nonneg hcore hE.le
    have hQ : 0 < A s₀ + e s₀ := by
      have hmono := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := s₀)
        (f := fun _ ↦ A 0 + e 0) (f' := fun _ ↦ 0)
        (B := fun s ↦ (A s + e s) * exp (p.μv * s))
        (B' := fun s ↦ (p.νL * L s - p.μv * A s + β * e s) * exp (p.μv * s) +
          (A s + e s) * (exp (p.μv * s) * p.μv))
        continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) (by simp)
        (((hAc.add hcont).mono hsub).mul (Continuous.continuousOn (by fun_prop)))
        (fun x hx => ((h.hasDerivWithinAt_adult x hx.1).add
          (he_deriv x).hasDerivWithinAt).mul
          (((hasDerivAt_id x).const_mul p.μv).exp.hasDerivWithinAt.congr_deriv
            (by simp [mul_comm])))
        ?_ (right_mem_Icc.2 hs₀T.1)
      · have h0 : 0 < A 0 + e 0 := by linarith [he_pos 0]
        have := lt_of_lt_of_le h0 hmono
        exact pos_of_mul_pos_left this (exp_pos _).le
      · intro x hx
        obtain ⟨hPx, -⟩ := hbefore x hx
        have hE := exp_pos (p.μv * x)
        have h5 : β * e x = 2 * (p.r * p.b) * e x + p.νL * e x + e x := by rw [hβ]; ring
        have h6 : 0 < p.νL * (L x + e x) := mul_pos p.νL_pos hPx
        have h7 : 0 < p.r * p.b * e x := mul_pos hrb (he_pos x)
        have h8 : 0 < p.μv * e x := mul_pos p.μv_pos (he_pos x)
        have hcore : 0 ≤ p.νL * L x - p.μv * A x + β * e x + (A x + e x) * p.μv := by
          have h9 : p.νL * L x - p.μv * A x + β * e x + (A x + e x) * p.μv =
              p.νL * (L x + e x) + 2 * (p.r * p.b * e x) + e x + p.μv * e x := by
            rw [h5]; ring
          rw [h9]
          linarith [he_pos x]
        change 0 ≤ (p.νL * L x - p.μv * A x + β * e x) * exp (p.μv * x) +
          (A x + e x) * (exp (p.μv * x) * p.μv)
        have h10 : (p.νL * L x - p.μv * A x + β * e x) * exp (p.μv * x) +
            (A x + e x) * (exp (p.μv * x) * p.μv) =
            (p.νL * L x - p.μv * A x + β * e x + (A x + e x) * p.μv) * exp (p.μv * x) := by ring
        rw [h10]
        exact mul_nonneg hcore hE.le
    rcases hs₀S.2 with h1 | h1
    · exact absurd (show L s₀ + e s₀ ≤ 0 from h1) (not_le.2 hP)
    · exact absurd (show A s₀ + e s₀ ≤ 0 from h1) (not_le.2 hQ)
  have hexp : 0 < exp (β * T) := exp_pos _
  constructor
  · by_contra hneg
    push Not at hneg
    set ε := min (K / exp (β * T)) (-L T / exp (β * T)) with hε
    have hεpos : 0 < ε := lt_min (div_pos hK hexp) (div_pos (by linarith) hexp)
    have h1 : ε * exp (β * T) ≤ K := by
      rw [← le_div_iff₀ hexp]
      exact min_le_left _ _
    have h2 : ε * exp (β * T) ≤ -L T := by
      rw [← le_div_iff₀ hexp]
      exact min_le_right _ _
    linarith [(key ε hεpos h1).1]
  · by_contra hneg
    push Not at hneg
    set ε := min (K / exp (β * T)) (-A T / exp (β * T)) with hε
    have hεpos : 0 < ε := lt_min (div_pos hK hexp) (div_pos (by linarith) hexp)
    have h1 : ε * exp (β * T) ≤ K := by
      rw [← le_div_iff₀ hexp]
      exact min_le_left _ _
    have h2 : ε * exp (β * T) ≤ -A T := by
      rw [← le_div_iff₀ hexp]
      exact min_le_right _ _
    linarith [(key ε hεpos h1).2]

/-- **Positive invariance of the box for a constant carrying capacity.** Let
$r, b, \nu_L, \mu_L, \mu_v > 0$ be the sex ratio, the daily egg output, the maturation rate and the
mortalities of the aquatic stages and of adult females, and let $K > 0$ be a constant carrying
capacity. Let $(L, A)$ be a solution on $[0, \infty)$ of

$$L' = rbA\Big(1 - \frac{L}{K}\Big) - (\nu_L + \mu_L)L, \qquad A' = \nu_L L - \mu_v A,$$

that is, a pair of functions continuous on $[0, \infty)$ whose right derivatives at every
$t \ge 0$ are given by these equations. If $(L(0), A(0))$ lies in the compact set

$$\mathcal K = \Big\{(L, A) : 0 \le L \le K,\ 0 \le A \le \frac{\nu_L}{\mu_v}K\Big\},$$

then $(L(t), A(t))$ lies in $\mathcal K$ for every $t \ge 0$.

Source: as stated on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
theorem invariant_of_constant_capacity (p : Params) {K : ℝ} {L A : ℝ → ℝ}
    (h : IsSolution p (fun _ ↦ K) L A) (hL0 : 0 ≤ L 0) (hLK : L 0 ≤ K) (hA0 : 0 ≤ A 0)
    (hAK : A 0 ≤ p.νL / p.μv * K) :
    ∀ t, 0 ≤ t → 0 ≤ L t ∧ L t ≤ K ∧ 0 ≤ A t ∧ A t ≤ p.νL / p.μv * K := by
  have hL : ∀ s, 0 ≤ s → L s ≤ K := fun s hs => aquatic_le p h hLK hs
  intro t ht
  obtain ⟨h1, h2⟩ := nonneg_of_le p h hL hL0 hA0 ht
  exact ⟨h1, hL t ht, h2, adult_le p h hL hAK ht⟩

/-! ### The periodic carrying capacity -/

-- Between two removals, a solution of the impulsive equation is explicit.
private lemma IsCapacitySolution.eq_of_mem {c : Control} {γ : ℕ → Ioo (0 : ℝ) 1} {K : ℝ → ℝ}
    (hK : IsCapacitySolution c γ K) (n : ℕ) {t : ℝ} (ht : t ∈ Ico (n * c.τ) ((n + 1) * c.τ)) :
    K t = c.Kmax + (K (n * c.τ) - c.Kmax) * exp (-c.rK * (t - n * c.τ)) := by
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0]
    simp
  set a : ℝ := n * c.τ with ha
  set φ : ℝ → ℝ := fun s ↦ (K s - c.Kmax) * exp (c.rK * (s - a)) with hφ
  have hφc : ContinuousOn φ (Icc a t) :=
    ((hK.continuousOn n).mono (Icc_subset_Ico_right ht.2)).sub continuousOn_const |>.mul
      (Continuous.continuousOn (by fun_prop))
  have hφd : ∀ s ∈ Ioo a t, HasDerivAt φ 0 s := by
    intro s hs
    have hK' := hK.hasDerivAt n s ⟨hs.1, hs.2.trans ht.2⟩
    have h1 := (hK'.sub_const c.Kmax).mul
      (((hasDerivAt_id s).sub_const a).const_mul c.rK).exp
    exact h1.congr_deriv (by simp only [id]; ring)
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) h0 hφc hφd
  have hEq : φ t = φ a := by
    have hne : t - a ≠ 0 := sub_ne_zero.2 h0.ne'
    field_simp at hd'
    linarith
  simp only [hφ, sub_self, mul_zero, exp_zero, mul_one] at hEq
  have hexp : exp (c.rK * (t - a)) * exp (-c.rK * (t - a)) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  calc K t = c.Kmax + (K t - c.Kmax) * exp (c.rK * (t - a)) * exp (-c.rK * (t - a)) := by
        rw [mul_assoc, hexp, mul_one]; ring
    _ = c.Kmax + (K a - c.Kmax) * exp (-c.rK * (t - a)) := by rw [hEq]

-- The value after a removal, from the value after the previous one.
private lemma IsCapacitySolution.pulse_eq {c : Control} {γ : ℕ → Ioo (0 : ℝ) 1} {K : ℝ → ℝ}
    (hK : IsCapacitySolution c γ K) (n : ℕ) :
    K ((n + 1) * c.τ) =
      (1 - (γ (n + 1) : ℝ)) * (c.Kmax + (K (n * c.τ) - c.Kmax) * exp (-c.rK * c.τ)) := by
  obtain ⟨ℓ, hℓ, h1⟩ := hK.pulse n
  have hlt : (n : ℝ) * c.τ < (n + 1) * c.τ := by nlinarith [c.τ_pos]
  set F : ℝ → ℝ := fun s ↦ c.Kmax + (K (n * c.τ) - c.Kmax) * exp (-c.rK * (s - n * c.τ))
  have hF : Tendsto F (𝓝[<] ((n + 1) * c.τ)) (𝓝 (F ((n + 1) * c.τ))) :=
    ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds)
  have hEq : K =ᶠ[𝓝[<] ((n + 1) * c.τ)] F := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    exact hK.eq_of_mem n ⟨hs.1.le, hs.2⟩
  have hℓ' : ℓ = F ((n + 1) * c.τ) := tendsto_nhds_unique hℓ (hF.congr' hEq.symm)
  rw [h1, hℓ']
  simp only [F]
  ring_nf

-- The explicit formula of the periodic carrying capacity on `[nτ, (n+1)τ)`.
private lemma periodicCapacity_eq (c : Control) (γ : Ioo (0 : ℝ) 1) (n : ℤ) {t : ℝ}
    (ht : t ∈ Ico (n * c.τ) ((n + 1) * c.τ)) :
    periodicCapacity c γ t =
      (1 - γ * exp (-c.rK * (t - n * c.τ)) / (1 - (1 - γ) * exp (-c.rK * c.τ))) * c.Kmax := by
  have hτ := c.τ_pos
  have hfr : Int.fract (t / c.τ) = t / c.τ - n := by
    rw [Int.fract_eq_iff]
    refine ⟨?_, ?_, n, by ring⟩
    · rw [sub_nonneg, le_div_iff₀ hτ]; exact ht.1
    · rw [sub_lt_iff_lt_add', div_lt_iff₀ hτ]; linarith [ht.2]
  have hmul : c.τ * Int.fract (t / c.τ) = t - n * c.τ := by
    rw [hfr]
    field_simp
  unfold periodicCapacity
  rw [hmul]

private lemma denom_pos (c : Control) (γ : Ioo (0 : ℝ) 1) :
    0 < 1 - (1 - (γ : ℝ)) * exp (-c.rK * c.τ) := by
  have h1 : exp (-c.rK * c.τ) < 1 := by
    rw [exp_lt_one_iff]; nlinarith [c.rK_pos, c.τ_pos]
  have h2 := γ.2.1
  have h3 := γ.2.2
  nlinarith [exp_pos (-c.rK * c.τ)]

private lemma isCapacitySolution_periodicCapacity (c : Control) (γ : Ioo (0 : ℝ) 1) :
    IsCapacitySolution c (fun _ ↦ γ) (periodicCapacity c γ) := by
  set D := 1 - (1 - (γ : ℝ)) * exp (-c.rK * c.τ) with hD
  have hDpos : 0 < D := denom_pos c γ
  -- the explicit function on the `n`-th interval
  set E : ℤ → ℝ → ℝ := fun n s ↦ (1 - γ * exp (-c.rK * (s - n * c.τ)) / D) * c.Kmax with hE
  have hEc : ∀ n, Continuous (E n) := fun n => by fun_prop
  have hEd : ∀ (n : ℤ) s, HasDerivAt (E n) (c.rK * (c.Kmax - E n s)) s := by
    intro n s
    have h1 := ((((hasDerivAt_id s).sub_const ((n : ℝ) * c.τ)).const_mul (-c.rK)).exp.const_mul
      (γ : ℝ)).div_const D |>.const_sub 1 |>.mul_const c.Kmax
    change HasDerivAt (fun s ↦ (1 - γ * exp (-c.rK * (s - n * c.τ)) / D) * c.Kmax)
      (c.rK * (c.Kmax - (1 - γ * exp (-c.rK * (s - n * c.τ)) / D) * c.Kmax)) s
    exact h1.congr_deriv (by simp only [id]; field_simp; ring)
  have hEq : ∀ (n : ℕ), EqOn (periodicCapacity c γ) (E n) (Ico (n * c.τ) ((n + 1) * c.τ)) := by
    intro n t ht
    have := periodicCapacity_eq c γ n (by exact_mod_cast ht)
    rw [this]
  refine ⟨fun n t ht => ?_, fun n => ?_, fun n => ?_⟩
  · have hev : periodicCapacity c γ =ᶠ[𝓝 t] E n := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hEq n (Ioo_subset_Ico_self hs)
    rw [hEq n (Ioo_subset_Ico_self ht)]
    exact (hEd n t).congr_of_eventuallyEq hev
  · exact (hEc n).continuousOn.congr (hEq n)
  · have hlt : (n : ℝ) * c.τ < (n + 1) * c.τ := by nlinarith [c.τ_pos]
    refine ⟨E n ((n + 1) * c.τ), ?_, ?_⟩
    · have hev : periodicCapacity c γ =ᶠ[𝓝[<] ((n + 1) * c.τ)] E n := by
        filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
        exact hEq n (Ioo_subset_Ico_self hs)
      exact ((hEc n).tendsto _).mono_left nhdsWithin_le_nhds |>.congr' hev.symm
    · have h1 : ((n + 1 : ℕ) : ℝ) * c.τ ∈
          Ico (((n + 1 : ℕ) : ℝ) * c.τ) ((((n + 1 : ℕ) : ℝ) + 1) * c.τ) :=
        ⟨le_rfl, by nlinarith [c.τ_pos]⟩
      have h2 := hEq (n + 1) h1
      push_cast at h2
      rw [h2]
      simp only [hE]
      push_cast
      have hq : -c.rK * ((n + 1) * c.τ - n * c.τ) = -c.rK * c.τ := by ring
      rw [hq, sub_self, mul_zero, exp_zero]
      field_simp
      rw [hD]
      simp only [neg_mul]
      ring

/-- **Periodic carrying capacity under impulsive breeding-site removal.** Let
$r_K, K_{\max}, \tau > 0$ be the regrowth rate of breeding sites, the maximal carrying capacity and
the period of the removal campaigns, and let $\gamma \in (0, 1)$ be the fraction of breeding sites
removed at each campaign. Consider the impulsive equation

$$K' = r_K(K_{\max} - K), \qquad K\big((n\tau)^+\big) = (1 - \gamma)K(n\tau) \quad (n \ge 1),$$

whose solutions on $[0, \infty)$ are the functions that are continuous on every interval
$[n\tau, (n + 1)\tau)$ with $n \ge 0$ and satisfy the differential equation at its interior points,
and that at every pulse time $n\tau$ with $n \ge 1$ have a limit $\ell$ from the left and the value
$(1 - \gamma)\ell$. Then the function

$$K_{per}(t) = \Big(1 - \frac{\gamma e^{-r_K(t - n\tau)}}
{1 - (1 - \gamma)e^{-r_K\tau}}\Big)K_{\max},
\qquad t \in [n\tau, (n + 1)\tau),\ n \in \mathbb Z,$$

is a $\tau$-periodic solution, and every solution $K$ converges to it: $K(t) - K_{per}(t) \to 0$ as
$t \to \infty$.

Source: as stated on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
theorem periodic_carrying_capacity (c : Control) (γ : Ioo (0 : ℝ) 1) :
    IsCapacitySolution c (fun _ ↦ γ) (periodicCapacity c γ) ∧
      Function.Periodic (periodicCapacity c γ) c.τ ∧
      (∀ (n : ℤ) (t : ℝ), t ∈ Ico (n * c.τ) ((n + 1) * c.τ) →
        periodicCapacity c γ t =
          (1 - γ * exp (-c.rK * (t - n * c.τ)) / (1 - (1 - γ) * exp (-c.rK * c.τ))) * c.Kmax) ∧
      ∀ K : ℝ → ℝ, IsCapacitySolution c (fun _ ↦ γ) K →
        Tendsto (fun t ↦ K t - periodicCapacity c γ t) atTop (𝓝 0) := by
  have hτ := c.τ_pos
  have hP := isCapacitySolution_periodicCapacity c γ
  refine ⟨hP, fun t => ?_, fun n t ht => periodicCapacity_eq c γ n ht, fun K hK => ?_⟩
  · unfold periodicCapacity
    rw [show (t + c.τ) / c.τ = t / c.τ + 1 by field_simp, Int.fract_add_one]
  -- the differences at the removal times contract by the factor `ρ = (1 - γ) e^{-r_K τ}`
  set ρ : ℝ := (1 - (γ : ℝ)) * exp (-c.rK * c.τ) with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith [γ.2.2]) (exp_pos _).le
  have hρ1 : ρ < 1 := by have := denom_pos c γ; linarith
  set d : ℕ → ℝ := fun n ↦ K (n * c.τ) - periodicCapacity c γ (n * c.τ) with hd
  have hstep : ∀ k : ℕ, d (k + 1) = ρ * d k := by
    intro k
    simp only [hd]
    push_cast
    rw [hK.pulse_eq k, hP.pulse_eq k, hρ]
    ring
  have hdn : ∀ n : ℕ, d n = ρ ^ n * d 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [hstep, ih, pow_succ]; ring
  have hbound : ∀ t, 0 ≤ t → ‖K t - periodicCapacity c γ t‖ ≤ ρ ^ ⌊t / c.τ⌋₊ * |d 0| := by
    intro t ht
    set n := ⌊t / c.τ⌋₊ with hn
    have hmem : t ∈ Ico ((n : ℝ) * c.τ) ((n + 1) * c.τ) := by
      have h1 := Nat.floor_le (div_nonneg ht hτ.le)
      have h2 := Nat.lt_floor_add_one (t / c.τ)
      rw [← hn] at h1 h2
      constructor
      · rwa [le_div_iff₀ hτ] at h1
      · rwa [div_lt_iff₀ hτ] at h2
    have e1 := hK.eq_of_mem n hmem
    have e2 := hP.eq_of_mem n hmem
    have hdiff : K t - periodicCapacity c γ t = d n * exp (-c.rK * (t - n * c.τ)) := by
      rw [e1, e2]; simp only [hd]; ring
    rw [hdiff, hdn n, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ0 n),
      abs_of_pos (exp_pos _)]
    have hexp : exp (-c.rK * (t - n * c.τ)) ≤ 1 := by
      rw [exp_le_one_iff]; nlinarith [c.rK_pos, hmem.1]
    have := mul_nonneg (pow_nonneg hρ0 n) (abs_nonneg (d 0))
    nlinarith
  have hfloor : Tendsto (fun t : ℝ ↦ ⌊t / c.τ⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hτ)
  have hlim : Tendsto (fun t : ℝ ↦ ρ ^ ⌊t / c.τ⌋₊ * |d 0|) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp hfloor).mul_const |d 0|
  exact squeeze_zero_norm' (eventually_atTop.2 ⟨0, hbound⟩) hlim

/-! ### The linearization at the trivial equilibrium and the source's extinction bound -/

/-- **The trivial equilibrium is linearly unstable when the offspring number exceeds one.** Let
$r, b, \nu_L, \mu_L, \mu_v > 0$ be the sex ratio, the daily egg output, the maturation rate and the
mortalities of the aquatic stages and of adult females, with basic offspring number
$\mathcal N = \nu_L r b/((\nu_L + \mu_L)\mu_v)$. For every value $K$ of the carrying capacity, the
right-hand side

$$(L, A) \mapsto \Big(rbA\Big(1 - \frac{L}{K}\Big) - (\nu_L + \mu_L)L,\ \nu_L L - \mu_v A\Big)$$

of the mosquito model has, at $(0, 0)$, the derivative given by the constant matrix

$$J = \begin{pmatrix} -(\nu_L + \mu_L) & rb \\ \nu_L & -\mu_v \end{pmatrix},$$

whose determinant is $(\nu_L + \mu_L)\mu_v(1 - \mathcal N)$. If $\mathcal N > 1$, then $J$ has an
eigenvalue with positive real part. This specializes the instability criterion for real
$2 \times 2$ matrices: a negative determinant gives such an eigenvalue.

Source: as stated on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
theorem linearization_at_zero (p : Params) (K : ℝ) :
    HasFDerivAt (fun x : Fin 2 → ℝ ↦
        ![p.r * p.b * x 1 * (1 - x 0 / K) - (p.νL + p.μL) * x 0, p.νL * x 0 - p.μv * x 1])
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' !![-(p.νL + p.μL), p.r * p.b; p.νL, -p.μv])) 0 ∧
      (!![-(p.νL + p.μL), p.r * p.b; p.νL, -p.μv] : Matrix (Fin 2) (Fin 2) ℝ).det =
        (p.νL + p.μL) * p.μv * (1 - offspringNumber p) ∧
      (1 < offspringNumber p →
        ∃ z ∈ spectrum ℂ ((!![-(p.νL + p.μL), p.r * p.b; p.νL, -p.μv] :
          Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)), 0 < z.re) := by
  have hνμ : 0 < p.νL + p.μL := add_pos p.νL_pos p.μL_pos
  have hμ := p.μv_pos
  have hdet : (!![-(p.νL + p.μL), p.r * p.b; p.νL, -p.μv] : Matrix (Fin 2) (Fin 2) ℝ).det =
      (p.νL + p.μL) * p.μv * (1 - offspringNumber p) := by
    rw [Matrix.det_fin_two_of, offspringNumber]
    field_simp
  refine ⟨?_, hdet, fun hN => ?_⟩
  · refine hasFDerivAt_pi'.2 fun i => ?_
    have hx0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) (ContinuousLinearMap.proj 0) (0 : Fin 2 → ℝ) :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 0
    have hx1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1) (ContinuousLinearMap.proj 1) (0 : Fin 2 → ℝ) :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 0
    fin_cases i
    · have h := ((hx1.const_mul (p.r * p.b)).mul ((hasFDerivAt_const (1 : ℝ) (0 : Fin 2 → ℝ)).sub
        (hx0.mul_const K⁻¹))).sub (hx0.const_mul (p.νL + p.μL))
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · refine ContinuousLinearMap.ext fun v => ?_
        simp only [Pi.zero_apply, mul_zero, Fin.isValue, zero_sub, smul_neg, zero_smul, neg_zero,
          Pi.sub_apply, zero_mul, sub_zero, one_smul, zero_add, sub_apply, smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
          Fin.zero_eta, neg_add_rev, ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.cons_mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          neg_mul, Matrix.empty_mulVec]
        ring
      · simp [div_eq_mul_inv]
    · have h := (hx0.const_mul p.νL).sub (hx1.const_mul p.μv)
      refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · refine ContinuousLinearMap.ext fun v => ?_
        simp only [Fin.isValue, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one, neg_add_rev,
          ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.cons_mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          neg_mul, Matrix.empty_mulVec]
        ring
      · simp
  · -- the instability criterion `exists_spectrum_re_pos_iff` for real `2 × 2` matrices
    refine (exists_spectrum_re_pos_iff _).2 (Or.inr ?_)
    rw [hdet]
    have : 0 < (p.νL + p.μL) * p.μv := mul_pos hνμ hμ
    nlinarith

/-- **The source's extinction bound exceeds one.** Let $r, b, \nu_L, \mu_L, \mu_v > 0$ be the sex
ratio, the daily egg output, the maturation rate and the mortalities of the aquatic stages and of
adult females, with basic offspring number $\mathcal N = \nu_L r b/((\nu_L + \mu_L)\mu_v)$; let
$r_K, \tau > 0$ be the regrowth rate of breeding sites and the period of the removal campaigns, let
$\gamma \in (0, 1)$ be the fraction removed at each campaign, and put
$C = r_K\gamma/(1 - e^{-r_K\tau})$. The bound

$$B = \Big(1 + \frac{\mu_v}{\nu_L}C\Big)\Big(1 + \frac{1}{\nu_L + \mu_L}C\Big)$$

exceeds $1$, and so does the same expression for every $C > 0$; in particular, replacing $C$ by
$e^{-r_K\tau}C$ still gives a bound greater than $1$.

For $\mu_v = \nu_L = 1$, $\mu_L = 1/100$, $rb = 101/10$, $\gamma = 1/2$, $\tau = 1$ and $r_K = 10$,
one has $\mathcal N = 10$ and $35.7 < B < 35.8$. So for $1 < \mathcal N \le B$, as in this example,
the bound holds while the trivial equilibrium is linearly unstable.

Source: Derived here from the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which gives this counterexample against the source's claim, in its Propositions 4 and 5, that every
solution of the impulsive model converges to the trivial equilibrium when $\mathcal N \le B$, and
credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
theorem source_extinction_bound (p : Params) (c : Control) (γ : Ioo (0 : ℝ) 1) :
    (∀ C : ℝ, 0 < C → 1 < (1 + p.μv / p.νL * C) * (1 + 1 / (p.νL + p.μL) * C)) ∧
    (let C := c.rK * γ / (1 - exp (-c.rK * c.τ))
    let B := (1 + p.μv / p.νL * C) * (1 + 1 / (p.νL + p.μL) * C)
    p.νL = 1 → p.μv = 1 → p.μL = 1 / 100 → p.r * p.b = 101 / 10 → c.rK = 10 →
      c.τ = 1 → (γ : ℝ) = 1 / 2 → offspringNumber p = 10 ∧ 357 / 10 < B ∧ B < 358 / 10) := by
  refine ⟨fun C hC => ?_, ?_⟩
  · have h1 : 0 < p.μv / p.νL * C := mul_pos (div_pos p.μv_pos p.νL_pos) hC
    have h2 : 0 < 1 / (p.νL + p.μL) * C :=
      mul_pos (one_div_pos.2 (add_pos p.νL_pos p.μL_pos)) hC
    nlinarith
  intro C B hν hμv hμL hrb hrK hτ hγ
  have hN : offspringNumber p = 10 := by
    rw [offspringNumber, hν, hμv, hμL, mul_assoc, hrb]; norm_num
  -- `e^{-10} < 1/1000`, from `e > 2.7`
  have he10 : exp (-10) < 1 / 1000 := by
    have h1 : (2.7 : ℝ) ^ 10 < exp 1 ^ 10 :=
      pow_lt_pow_left₀ (lt_trans (by norm_num) exp_one_gt_d9) (by norm_num) (by norm_num)
    have h2 : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
    have h3 : (1000 : ℝ) < exp 10 := by
      rw [h2]
      have : (1000 : ℝ) < 2.7 ^ 10 := by norm_num
      linarith
    rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    linarith
  have hCv : C = 5 / (1 - exp (-10)) := by
    simp only [C, hrK, hτ, hγ]; norm_num
  have he0 := exp_pos (-10 : ℝ)
  have hC5 : 5 < C := by
    rw [hCv, lt_div_iff₀ (by linarith)]; nlinarith
  have hC6 : C < 5000 / 999 := by
    rw [hCv, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have hB : B = (1 + C) * (1 + 100 / 101 * C) := by
    simp only [B, hν, hμv, hμL]; norm_num
  refine ⟨hN, ?_, ?_⟩ <;> rw [hB] <;> nlinarith

/-- **The persistence threshold increases with the removed fraction.** Let
$r, b, \nu_L, \mu_L, \mu_v > 0$ be the sex ratio, the daily egg output, the maturation rate and the
mortalities of the aquatic stages and of adult females, and let $r_K, \tau > 0$ be the regrowth rate
of breeding sites and the period of the removal campaigns. For a removed fraction
$\gamma \in (0, 1)$ put $C(\gamma) = r_K\gamma/(1 - e^{-r_K\tau})$. Then
$\gamma \mapsto C(\gamma)/(1 - \gamma)$ is strictly increasing on $(0, 1)$, and so is the
persistence threshold

$$\gamma \mapsto \Big(1 + \frac{\mu_v}{\nu_L}\frac{C(\gamma)}{1 - \gamma}\Big)
\Big(1 + \frac{1}{\nu_L + \mu_L}\frac{C(\gamma)}{1 - \gamma}\Big).$$

So households that reduce their protective effort in response to public mechanical control, which
lowers the removed fraction, lower the persistence threshold.

Source: as stated on the repository page
[Periodic carrying capacity and persistence thresholds under impulsive breeding-site removal](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/behavior-and-control/quarantine-and-hospitalization-intervention-models/optimal-and-feedback-control-of-epidemics/periodic-mechanical-control-of-mosquito-breeding-sites/periodic-carrying-capacity-and-persistence-thresholds-under-impulsive-breeding-site-removal.md),
which credits [Y. Dumont and J. Thuilliez, *Human behaviors: a threat for mosquito control?*
(Propositions 1–5, Theorem 1 (periodic cooperative systems))][dumont2015human]
(not read; unverified). -/
theorem persistenceThreshold_strictMonoOn (p : Params) (c : Control) :
    StrictMonoOn (fun g : ℝ ↦ c.rK * g / (1 - exp (-c.rK * c.τ)) / (1 - g)) (Ioo 0 1) ∧
      StrictMonoOn (fun g : ℝ ↦
        (1 + p.μv / p.νL * (c.rK * g / (1 - exp (-c.rK * c.τ)) / (1 - g))) *
          (1 + 1 / (p.νL + p.μL) * (c.rK * g / (1 - exp (-c.rK * c.τ)) / (1 - g)))) (Ioo 0 1) := by
  have hq : exp (-c.rK * c.τ) < 1 := by rw [exp_lt_one_iff]; nlinarith [c.rK_pos, c.τ_pos]
  set k := c.rK / (1 - exp (-c.rK * c.τ)) with hk
  have hkpos : 0 < k := div_pos c.rK_pos (by linarith)
  have hform : ∀ g : ℝ, c.rK * g / (1 - exp (-c.rK * c.τ)) / (1 - g) = k * (g / (1 - g)) := by
    intro g; rw [hk]; ring
  have hmono : StrictMonoOn (fun g : ℝ ↦ c.rK * g / (1 - exp (-c.rK * c.τ)) / (1 - g))
      (Ioo 0 1) := by
    intro g₁ hg₁ g₂ hg₂ hlt
    simp only [hform]
    refine mul_lt_mul_of_pos_left ?_ hkpos
    rw [div_lt_div_iff₀ (by linarith [hg₁.2]) (by linarith [hg₂.2])]
    nlinarith
  refine ⟨hmono, fun g₁ hg₁ g₂ hg₂ hlt => ?_⟩
  have h12 := hmono hg₁ hg₂ hlt
  have hpos : 0 < c.rK * g₁ / (1 - exp (-c.rK * c.τ)) / (1 - g₁) := by
    rw [hform]; exact mul_pos hkpos (div_pos hg₁.1 (by linarith [hg₁.2]))
  have ha : 0 < p.μv / p.νL := div_pos p.μv_pos p.νL_pos
  have hb : 0 < 1 / (p.νL + p.μL) := one_div_pos.2 (add_pos p.νL_pos p.μL_pos)
  simp only at h12 ⊢
  set u₁ := c.rK * g₁ / (1 - exp (-c.rK * c.τ)) / (1 - g₁)
  set u₂ := c.rK * g₂ / (1 - exp (-c.rK * c.τ)) / (1 - g₂)
  have h3 : 1 + p.μv / p.νL * u₁ < 1 + p.μv / p.νL * u₂ := by nlinarith
  have h4 : 1 + 1 / (p.νL + p.μL) * u₁ < 1 + 1 / (p.νL + p.μL) * u₂ := by nlinarith
  have h5 : 0 < 1 + p.μv / p.νL * u₁ := by nlinarith
  have h6 : 0 < 1 + 1 / (p.νL + p.μL) * u₁ := by nlinarith
  exact mul_lt_mul'' h3 h4 h5.le h6.le

end Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
