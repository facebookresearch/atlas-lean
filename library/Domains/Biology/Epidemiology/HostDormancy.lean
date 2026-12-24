/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNLLN
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases

/-!
# Contact-mediated host dormancy

The count process, its virus-free equilibrium and a fixed-time-horizon law of large numbers
for the model on the ATLAS page *Invasion of a lytic virus into a host population with
contact-mediated dormancy*. The algebraic results concern the two-type mean matrix and the
extinction polynomial on that page.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace MathlibExt.Biology.Epidemiology.HostDormancy

open MathlibExt.Biology.Dynamics
open StochasticCRNNonExplosion StochasticCRNLLN

/-- For real parameters, the division rate $Λ$ and baseline death rate $μ₁$ satisfy
$0 < μ₁ < Λ$. Competition $C$, contact $D$, recovery $r$, lysis $v$, resuscitation $σ$ and
virion decay $μ₂$ are positive. Dormancy
has probability $0 < q < 1$ per contact, dormant mortality is $κμ₁$ with $κ ≥ 0$, and the
burst size $m$ is a positive integer. -/
structure Parameters where
  Λ : ℝ
  μ₁ : ℝ
  C : ℝ
  D : ℝ
  q : ℝ
  r : ℝ
  v : ℝ
  σ : ℝ
  κ : ℝ
  μ₂ : ℝ
  m : ℕ
  μ₁_pos : 0 < μ₁
  growth : μ₁ < Λ
  C_pos : 0 < C
  D_pos : 0 < D
  q_pos : 0 < q
  q_lt : q < 1
  r_pos : 0 < r
  v_pos : 0 < v
  σ_pos : 0 < σ
  κ_nonneg : 0 ≤ κ
  μ₂_pos : 0 < μ₂
  m_pos : 0 < m

/-- The nine possible events. A contact either induces dormancy or causes infection. -/
inductive Channel
  | division | death | decay | dormancy | infection | recovery | lysis | wake | dormantDeath
  deriving DecidableEq

open Channel in
instance instFintypeChannel : Fintype Channel where
  elems := {division, death, decay, dormancy, infection, recovery, lysis, wake, dormantDeath}
  complete c := by cases c <;> simp

namespace Parameters

variable (p : Parameters)

/-- Reactants and products in the order active, dormant, infected, free virions.
Division turns one active host into two. Contact leading to dormancy leaves the virion free,
whereas infection consumes it. Recovery and waking return a host to activity. Lysis replaces
an infected host by $m$ virions. The two deaths and virion decay have no products. -/
def network : ComplexBalanced.ReactionNetwork (Fin 4) Channel where
  src
    | .division | .death => ![1, 0, 0, 0]
    | .decay => ![0, 0, 0, 1]
    | .dormancy | .infection => ![1, 0, 0, 1]
    | .recovery | .lysis => ![0, 0, 1, 0]
    | .wake | .dormantDeath => ![0, 1, 0, 0]
  prod
    | .division => ![2, 0, 0, 0]
    | .death | .decay | .dormantDeath => ![0, 0, 0, 0]
    | .dormancy => ![0, 1, 0, 1]
    | .infection => ![0, 0, 1, 0]
    | .recovery | .wake => ![1, 0, 0, 0]
    | .lysis => ![0, 0, 0, p.m]

/-- Macroscopic rates at real densities $(a,d,i,z)$ in network order. The rates of division,
active death and decay are $Λa$, $(μ₁+C(a+d+i))a$ and $μ₂z$. Dormancy and infection have
rates $qDaz$ and $(1-q)Daz$, recovery and lysis have rates $ri$ and $vi$, and waking and
dormant death have rates $σd$ and $κμ₁d$. -/
def rate : Channel → (Fin 4 → ℝ) → ℝ
  | .division, x => p.Λ * x 0
  | .death, x => (p.μ₁ + p.C * (x 0 + x 1 + x 2)) * x 0
  | .decay, x => p.μ₂ * x 3
  | .dormancy, x => p.q * p.D * x 0 * x 3
  | .infection, x => (1 - p.q) * p.D * x 0 * x 3
  | .recovery, x => p.r * x 2
  | .lysis, x => p.v * x 2
  | .wake, x => p.σ * x 1
  | .dormantDeath, x => p.κ * p.μ₁ * x 1

/-- Stochastic reaction network at natural scale $K$. For each channel the total intensity
at counts $n$ is $K$ times its macroscopic rate at $n/K$. At $K=0$ all intensities are zero
and division by zero gives zero. -/
def chain (K : ℕ) : StochasticCRN (Fin 4) Channel where
  network := p.network
  propensity c n := K * p.rate c (scaled K n)
  propensity_nonneg := by
    intro c n
    have := p.μ₁_pos
    have := p.μ₁_pos.trans p.growth
    have := p.C_pos
    have := p.μ₂_pos
    have := p.q_pos
    have := sub_pos.mpr p.q_lt
    have := p.D_pos
    have := p.r_pos
    have := p.v_pos
    have := p.σ_pos
    have := p.κ_nonneg
    cases c <;> simp only [rate, scaled] <;> positivity
  propensity_eq_zero := by
    intro c n h
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, p.network.src c i ≤ n i from h)
    cases c <;> fin_cases i <;> simp [network] at hi <;> simp [rate, scaled, hi]

/-- The active density $(Λ-μ₁)/C$ at the positive virus-free host equilibrium. -/
def hostDensity : ℝ := (p.Λ - p.μ₁) / p.C

/-- The virus-free host density is strictly positive. -/
theorem hostDensity_pos : 0 < p.hostDensity := div_pos (sub_pos.mpr p.growth) p.C_pos

/-- The constant path with active density $(Λ-μ₁)/C$ and all other densities zero
solves the mean-field equation of the nine-channel network. -/
theorem virusFree_solution :
    IsSolution p.network p.rate (fun _ => ![p.hostDensity, 0, 0, 0]) where
  hasDerivAt t _ i := by
    have h : p.μ₁ + p.C * p.hostDensity = p.Λ := by
      rw [hostDensity, mul_div_cancel₀ _ p.C_pos.ne']
      ring
    rw [← Finset.sum_subset (Finset.subset_univ {Channel.division, Channel.death})]
    · fin_cases i <;> norm_num [rate, reactionVector, network, h, hasDerivAt_const]
    · intro c _ hc
      cases c <;> simp [rate] at hc ⊢

/-- On a probability space, suppose the count paths satisfy the network time-change
equations almost surely for each natural scale $K$, with a unit Poisson clock per channel.
Assume measurable coordinates and locally integrable intensities along almost every path,
and convergence in probability of the initial counts divided by $K$ to the virus-free
equilibrium. Division by zero gives zero. For each fixed real $T$ and $ε>0$, the outer
probability of an $\ell^1$ deviation of the scaled counts by at least $ε$ from the equilibrium
at some time in $[0,T]$ tends to zero as $K$ tends to infinity. For $T<0$ the event is empty. -/
theorem tendsto_virusFree {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ℕ → Channel → ℝ≥0 → Ω → ℕ} {X : ℕ → Ω → ℝ → Fin 4 → ℕ}
    (hY : ∀ K c, IsPoissonProcess (Y K c) 1 μ)
    (hX : ∀ K, ∀ᵐ ω ∂μ, IsChainPath (p.chain K) (fun c u => Y K c u ω) (X K ω))
    (hinit : ∀ δ, 0 < δ → Tendsto (fun K => μ {ω | δ ≤
      deviation K (X K ω) (fun _ => ![p.hostDensity, 0, 0, 0]) 0}) atTop (𝓝 0))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun K => μ {ω | ∃ t ∈ Set.Icc 0 T,
      ε ≤ deviation K (X K ω) (fun _ => ![p.hostDensity, 0, 0, 0]) t}) atTop (𝓝 0) := by
  refine tendsto_measure_deviation_of_eq (C := p.chain) (G := p.network) (β := p.rate)
    (fun _ => rfl) ?_ (fun _ _ _ _ => rfl) hY hX p.virusFree_solution hinit T hε
  intro c
  have hc : ContDiff ℝ 1 (p.rate c) := by cases c <;> unfold rate <;> fun_prop
  exact hc.locallyLipschitz

/-- The coefficient $b=(1-q)D(Λ-μ₁)/C$ of the infection rate per free virion at the
virus-free host density. -/
def infectionCoeff : ℝ := (1 - p.q) * p.D * p.hostDensity

/-- The infection coefficient at the virus-free host density is positive. -/
theorem infectionCoeff_pos : 0 < p.infectionCoeff :=
  mul_pos (mul_pos (sub_pos.mpr p.q_lt) p.D_pos) p.hostDensity_pos

/-- The two-type mean matrix with parent types indexing rows, infected hosts first and free
virions second. Its rows are $(-(r+v),mv)$ and $(b,-(b+μ₂))$ for infection coefficient $b$. -/
def meanMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(p.r + p.v), p.m * p.v; p.infectionCoeff, -(p.infectionCoeff + p.μ₂)]

/-- At the virus-free active density and arbitrary real dormant, infected and free virion
densities $d,i,z$, the infected and free virion components of the mean-field drift form
the row vector $(i,z)J$, where $J$ is the two-type mean matrix. -/
theorem frozen_drift (d i z : ℝ) (j : Fin 2) :
    (∑ c, p.rate c ![p.hostDensity, d, i, z] * reactionVector p.network c j.succ.succ) =
      Matrix.vecMul ![i, z] p.meanMatrix j := by
  open Channel in
    have h : (Finset.univ : Finset Channel) =
        {division, death, decay, dormancy, infection, recovery, lysis, wake, dormantDeath} := rfl
  rw [h]
  fin_cases j <;>
    simp [rate, reactionVector, network, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      meanMatrix, infectionCoeff] <;> ring

/-- The determinant of the two-type mean matrix is $(r+v-mv)b+(r+v)μ₂$, where $b$ is the
infection coefficient. -/
theorem det_meanMatrix :
    p.meanMatrix.det = (p.r + p.v - p.m * p.v) * p.infectionCoeff + (p.r + p.v) * p.μ₂ := by
  simp [meanMatrix, Matrix.det_fin_two]
  ring

/-- The discriminant of the two-type characteristic polynomial, with $b$ denoting the
infection coefficient and $J$ the mean matrix, is $(r+v+b+μ₂)^2-4\det J$. -/
def discriminant : ℝ := (p.r + p.v + p.infectionCoeff + p.μ₂) ^ 2 - 4 * p.meanMatrix.det

/-- The discriminant of the two-type characteristic polynomial is strictly positive. -/
theorem discriminant_pos : 0 < p.discriminant := by
  rw [discriminant, det_meanMatrix]
  have h : 0 < (p.m : ℝ) := by exact_mod_cast p.m_pos
  have hprod := mul_pos (mul_pos h p.v_pos) p.infectionCoeff_pos
  linarith only [hprod, sq_nonneg (p.r + p.v - (p.infectionCoeff + p.μ₂))]

/-- The larger quadratic root $(-(r+v+b+μ₂)+\sqrt{Δ})/2$ for the infection coefficient $b$
and discriminant $Δ$. -/
def growthRate : ℝ :=
  (-(p.r + p.v + p.infectionCoeff + p.μ₂) + Real.sqrt p.discriminant) / 2

/-- The growth rate is the largest real eigenvalue of the two-type mean matrix. -/
theorem isGreatest_growthRate : IsGreatest (spectrum ℝ p.meanMatrix) p.growthRate := by
  let a := p.r + p.v + p.infectionCoeff + p.μ₂
  have hspec (x : ℝ) : x ∈ spectrum ℝ p.meanMatrix ↔ (2 * x + a) ^ 2 = p.discriminant := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
      discriminant, det_meanMatrix]
    rw [Matrix.det_fin_two]
    change (x - -(p.r + p.v)) * (x - -(p.infectionCoeff + p.μ₂)) -
      (0 - p.m * p.v) * (0 - p.infectionCoeff) = 0 ↔ _
    unfold a
    constructor <;> intro h <;> linarith only [h]
  constructor
  · rw [hspec, growthRate]
    change (2 * ((-a + Real.sqrt p.discriminant) / 2) + a) ^ 2 = _
    rw [show 2 * ((-a + Real.sqrt p.discriminant) / 2) + a = Real.sqrt p.discriminant by ring]
    exact Real.sq_sqrt p.discriminant_pos.le
  · intro x hx
    have h := Real.le_sqrt_of_sq_le ((hspec x).mp hx).le
    change x ≤ (-a + Real.sqrt p.discriminant) / 2
    linarith

/-- For infection coefficient $b$, the growth rate is positive exactly when
$(mv-(r+v))b > μ₂(r+v)$. -/
theorem growthRate_pos_iff :
    0 < p.growthRate ↔ p.μ₂ * (p.r + p.v) < (p.m * p.v - (p.r + p.v)) * p.infectionCoeff := by
  have ha := add_pos (add_pos (add_pos p.r_pos p.v_pos) p.infectionCoeff_pos) p.μ₂_pos
  rw [growthRate, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), ← sub_eq_neg_add, sub_pos,
    Real.lt_sqrt ha.le, discriminant, det_meanMatrix]
  constructor <;> intro h <;> linarith only [h]

/-- The extinction polynomial evaluated at a real argument $x$, with $b$ the infection
coefficient: $bv x^m/(r+v)-(b+μ₂)x+μ₂+br/(r+v)$. -/
def extinctionPolynomial (x : ℝ) : ℝ :=
  p.infectionCoeff * p.v / (p.r + p.v) * x ^ p.m - (p.infectionCoeff + p.μ₂) * x +
    p.μ₂ + p.infectionCoeff * p.r / (p.r + p.v)

/-- One is a root of the extinction polynomial for every admissible parameter choice. -/
theorem extinctionPolynomial_one : p.extinctionPolynomial 1 = 0 := by
  have h := (add_pos p.r_pos p.v_pos).ne'
  rw [extinctionPolynomial, one_pow]
  field_simp
  ring

/-- The extinction polynomial has a least nonnegative real root. It lies in $[0,1]$, and
is strictly below one exactly when the growth rate is positive. -/
theorem exists_least_root :
    ∃ s : ℝ, IsLeast {x | 0 ≤ x ∧ p.extinctionPolynomial x = 0} s ∧ s ≤ 1 ∧
      (s < 1 ↔ 0 < p.growthRate) := by
  let roots : Set ℝ := {x | 0 ≤ x ∧ p.extinctionPolynomial x = 0}
  have hone : 1 ∈ roots := ⟨zero_le_one, p.extinctionPolynomial_one⟩
  have hclosed : IsClosed roots :=
    isClosed_Ici.inter (isClosed_eq (by unfold extinctionPolynomial; fun_prop) continuous_const)
  have hleast := hclosed.isLeast_csInf ⟨1, hone⟩ ⟨0, fun _ hx => hx.1⟩
  refine ⟨sInf roots, hleast, hleast.2 hone, ?_⟩
  -- Factor out the known root before applying the intermediate value theorem.
  let b := p.infectionCoeff
  let g (x : ℝ) := b * p.v * (∑ i ∈ Finset.range p.m, x ^ i) - (b + p.μ₂) * (p.r + p.v)
  have hb : 0 < b := p.infectionCoeff_pos
  have hrv := add_pos p.r_pos p.v_pos
  have hfac (x : ℝ) : (p.r + p.v) * p.extinctionPolynomial x = g x * (x - 1) := by
    calc
      _ = b * p.v * (x ^ p.m - 1) - (b + p.μ₂) * (p.r + p.v) * (x - 1) := by
        unfold extinctionPolynomial b
        have := hrv.ne'
        field_simp
        ring
      _ = _ := by rw [← geom_sum_mul]; unfold g; ring
  have hzero : g 0 < 0 := by
    have hg : (∑ i ∈ Finset.range p.m, (0 : ℝ) ^ i) = 1 := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr p.m_pos) (fun i _ hi =>
        zero_pow hi), pow_zero]
    unfold g
    rw [hg]
    linarith only [mul_pos hb p.r_pos, mul_pos p.μ₂_pos hrv]
  have hcrit : 0 < p.growthRate ↔ 0 < g 1 := by
    rw [growthRate_pos_iff]
    simp only [g, b, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith only [h]
  rw [hcrit]
  constructor
  · intro hs
    have hroot := hfac (sInf roots)
    rw [hleast.1.2, mul_zero, eq_comm, mul_eq_zero] at hroot
    have hg := hroot.resolve_right (sub_ne_zero.mpr hs.ne)
    have hm : 1 < p.m := by
      by_contra! h
      have hm := le_antisymm h p.m_pos
      simp only [g, hm, Finset.sum_range_one, pow_zero] at hg hzero
      exact hzero.ne hg
    rw [← hg]
    unfold g
    simp only [sub_eq_add_neg, add_lt_add_iff_right]
    apply mul_lt_mul_of_pos_left _ (mul_pos hb p.v_pos)
    refine Finset.sum_lt_sum (fun i _ => pow_le_pow_left₀ hleast.1.1 hs.le i)
      ⟨1, Finset.mem_range.mpr hm, ?_⟩
    simpa using hs
  · intro h
    have hc : Continuous g := by unfold g; fun_prop
    obtain ⟨x, hx, hxg⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
      (show 0 ∈ Set.Ioo (g 0) (g 1) from ⟨hzero, h⟩)
    have heq := hfac x
    rw [hxg, zero_mul] at heq
    exact (hleast.2 ⟨hx.1.le, (mul_eq_zero.mp heq).resolve_left hrv.ne'⟩).trans_lt hx.2

end Parameters

end MathlibExt.Biology.Epidemiology.HostDormancy
