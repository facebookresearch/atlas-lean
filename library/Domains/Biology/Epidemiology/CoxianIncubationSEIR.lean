/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.StabilityInSet
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusVecMulVec

/-!
# SEIR model with Coxian-distributed incubation

An exposed individual passes through the incubation stages `E_n, …, E_1`. It leaves the stage
`E_i` at rate `λ_i` and then becomes infectious with probability `p_{i-1}`, or moves on to the
stage `E_{i-1}`; on leaving the last stage `E_1` it always becomes infectious (`p_0 = 1`). With
normalized population, birth and death rate `μ`, contact rate `β` and recovery rate `γ`, the
model `vectorField` is `S' = μ - β S I - μ S`, `E_n' = β S I - (λ_n + μ) E_n`,
`E_i' = (1 - p_i) λ_{i+1} E_{i+1} - (λ_i + μ) E_i` for `1 ≤ i < n`,
`I' = ∑_{i < n} p_i λ_{i+1} E_{i+1} - (γ + μ) I` and `R' = γ I - μ R`, on the simplex `Ω` of
nonnegative states of total `1` (`simplex`). In the code the stages are indexed by `Fin n`, the
index `i` standing for the stage `E_{i+1}`, so that `Params.rate i` is `λ_{i+1}` and
`Params.prob i` is `p_i`.

`Params` requires every exit rate and `γ` to be positive, `μ ≥ 0` and `p_0 = 1`. Below,
`reproductionNumber_eq`, `reproductionNumber_eq_div_of_mu_eq_zero` (for `μ = 0`) and
`not_isEndemicEquilibrium` also take `β ≥ 0` and `p_i ∈ [0, 1]`, and
`existsUnique_isEndemicEquilibrium` takes `β ≥ 0`, `p_i ∈ [0, 1]` and `μ > 0`.

## Main definitions

* `Params`, `State`, `vectorField`: the model.
* `simplex`, `simplexInterior`: the simplex `Ω` and its states with every coordinate positive.
* `newInfections`, `transfers`, `reproductionNumber`: the next-generation matrix of the infected
  compartments `E_n, …, E_1, I` at the disease-free state, and its spectral radius `R₀`.
* `incubationSurvival`: the sum `∑_i a_i ∏ λ / (λ + μ)`, the probability of surviving incubation
  when every `p_i` lies in `[0, 1]`.
* `diseaseFree`, `IsEndemicEquilibrium`: the disease-free state, and the equilibria in `Ω` with a
  positive infectious fraction.
* `IsLyapunovStableOn`, `IsGloballyAsymptoticallyStableOn`: stability of a state with respect to
  the solutions that start in a given set.

## Main results

* `reproductionNumber_eq`: `R₀ = β / (γ + μ) · incubationSurvival`, the product formula.
* `reproductionNumber_eq_div_of_mu_eq_zero`: `R₀ = β / γ` when `μ = 0`.
* `vectorField_diseaseFree`: the disease-free state is an equilibrium.
* `existsUnique_isEndemicEquilibrium`, `not_isEndemicEquilibrium`: there is exactly one endemic
  equilibrium if `R₀ > 1`, and there is none if `R₀ ≤ 1`.

The identity of the repository page between `R₀` and `β / (γ + μ)` times the Laplace transform at
`μ` of the incubation density is not stated here.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.CoxianIncubationSEIR

open Matrix Finset Filter Topology
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open MathlibExt.Analysis.ODE (IsForwardIntegralCurve IsLyapunovStableIn)

variable {n : ℕ} [NeZero n]

/-- **Parameters of the SEIR model with Coxian-distributed incubation.** The contact rate
$\beta$, the recovery rate $\gamma$, the birth and death rate $\mu$ and, for each of the $n$
incubation stages, its exit rate and the probability of becoming infectious on leaving it. The
stage with index $i$, counting from $0$, is the stage $E_{i+1}$: its exit rate is $\lambda_{i+1}$
and its probability is $p_i$, with $p_0 = 1$. Requiring every exit rate and $\gamma$ to be
positive and $\mu \ge 0$ is introduced here. The type does not require $\beta \ge 0$ or
$p_i \in [0, 1]$; the statements that need them assume them.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 2) (not read; unverified). -/
structure Params (n : ℕ) [NeZero n] where
  /-- The contact rate $\beta$. -/
  β : ℝ
  /-- The recovery rate $\gamma$. -/
  γ : ℝ
  /-- The birth and death rate $\mu$. -/
  μ : ℝ
  /-- The exit rate $\lambda_{i+1}$ of the stage $E_{i+1}$. -/
  rate : Fin n → ℝ
  /-- The probability $p_i$ of becoming infectious on leaving the stage $E_{i+1}$. -/
  prob : Fin n → ℝ
  rate_pos : ∀ i, 0 < rate i
  γ_pos : 0 < γ
  μ_nonneg : 0 ≤ μ
  prob_zero : prob 0 = 1

/-- **States of the SEIR model with Coxian-distributed incubation.** A state $(S, E, I, R)$ lists
the susceptible fraction $S$, the fractions $E$ in the incubation stages, the stage with index $i$
being the stage $E_{i+1}$, the infectious fraction $I$ and the removed fraction $R$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 2) (not read; unverified). -/
abbrev State (n : ℕ) := ℝ × (Fin n → ℝ) × ℝ × ℝ

/-- **The SEIR model with Coxian-distributed incubation.** The right-hand side of the system
$S' = \mu - \beta S I - \mu S$, $E_n' = \beta S I - (\lambda_n + \mu) E_n$,
$E_i' = (1 - p_i) \lambda_{i+1} E_{i+1} - (\lambda_i + \mu) E_i$ for $i = n - 1, \dots, 1$,
$I' = \sum_{i=0}^{n-1} p_i \lambda_{i+1} E_{i+1} - (\gamma + \mu) I$ and
$R' = \gamma I - \mu R$, at the state $(S, E, I, R)$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 2) (not read; unverified). -/
noncomputable def vectorField (p : Params n) (x : State n) : State n :=
  (p.μ - p.β * x.1 * x.2.2.1 - p.μ * x.1,
    fun i => (if h : (i : ℕ) + 1 < n then
        (1 - p.prob ⟨i + 1, h⟩) * p.rate ⟨i + 1, h⟩ * x.2.1 ⟨i + 1, h⟩
      else p.β * x.1 * x.2.2.1) - (p.rate i + p.μ) * x.2.1 i,
    ∑ i, p.prob i * p.rate i * x.2.1 i - (p.γ + p.μ) * x.2.2.1,
    p.γ * x.2.2.1 - p.μ * x.2.2.2)

/-- **The simplex $\Omega$.** The states $(S, E, I, R)$ with every coordinate nonnegative and
$S + \sum_j E_j + I + R = 1$. Reading the simplex as these states is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 2) (not read; unverified). -/
def simplex (n : ℕ) : Set (State n) :=
  {x | 0 ≤ x.1 ∧ (∀ i, 0 ≤ x.2.1 i) ∧ 0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧
    x.1 + ∑ i, x.2.1 i + x.2.2.1 + x.2.2.2 = 1}

/-- **The interior of the simplex $\Omega$.** The states $(S, E, I, R)$ with every coordinate
positive and $S + \sum_j E_j + I + R = 1$. Reading the interior of $\Omega$ as these states is
introduced here.

Source: introduced here. -/
def simplexInterior (n : ℕ) : Set (State n) :=
  {x | 0 < x.1 ∧ (∀ i, 0 < x.2.1 i) ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2 ∧
    x.1 + ∑ i, x.2.1 i + x.2.2.1 + x.2.2.2 = 1}

/-- **New infections at the disease-free state.** The matrix $F$, indexed by the infected
compartments (the incubation stages, then the infectious compartment $I$), of the rates at which
new infections appear: new infections $\beta S I$ enter the first stage $E_n$, whose index is the
largest one, `⊤`, so at $S = 1$ the only potentially nonzero entry of $F$ is $\beta$, in the row of
$E_n$ and the column of $I$. This splitting of
the equations of the infected compartments into new infections and other transfers is introduced
here.

Source: introduced here. -/
noncomputable def newInfections (p : Params n) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  of fun a b => if a = Sum.inl (⊤ : Fin n) ∧ b = Sum.inr () then p.β else 0

/-- **Transfers between the infected compartments.** The matrix $V$, indexed by the incubation
stages and then the infectious compartment $I$, of the rates of all transfers other than new
infections: the stage $E_{i+1}$ is left at rate $\lambda_{i+1} + \mu$ and gains
$(1 - p_{i+1}) \lambda_{i+2}$ per individual in the stage $E_{i+2}$, and $I$ is left at rate
$\gamma + \mu$ and gains $p_i \lambda_{i+1}$ per individual in the stage $E_{i+1}$. A gain enters
$V$ with a minus sign.

Source: introduced here. -/
noncomputable def transfers (p : Params n) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  of fun a b => match a, b with
    | Sum.inl i, Sum.inl j =>
      if i = j then p.rate i + p.μ
      else if (j : ℕ) = i + 1 then -((1 - p.prob j) * p.rate j) else 0
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl j => -(p.prob j * p.rate j)
    | Sum.inr _, Sum.inr _ => p.γ + p.μ

/-- **Basic reproduction number of the SEIR model with Coxian-distributed incubation.** The
spectral radius $R_0 = \rho(F V^{-1})$ of the next-generation matrix of the infected compartments
at the disease-free state, with $F$ the new infections and $V$ the other transfers.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 3) (not read; unverified). -/
noncomputable def reproductionNumber (p : Params n) : ℝ :=
  R0 (newInfections p) (transfers p)

/-- **Probability of surviving incubation.** The sum
$\sum_{i=0}^{n-1} a_i \prod_{k=1}^{n-i} \lambda_{n+1-k} / (\lambda_{n+1-k} + \mu)$ with
$a_i = p_i \prod_{j=1}^{n-1-i} (1 - p_{j+i})$. When every $p_i$ lies in $[0, 1]$, this is the
probability $a_i$ that an individual entering the first stage $E_n$ becomes infectious on leaving
the stage $E_{i+1}$, times the probability that it survives the stages $E_n, \dots, E_{i+1}$,
summed over $i$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 3) (not read; unverified). -/
noncomputable def incubationSurvival (p : Params n) : ℝ :=
  ∑ i, p.prob i * (∏ j ∈ Ioi i, (1 - p.prob j)) * ∏ j ∈ Ici i, p.rate j / (p.rate j + p.μ)

/-- **The disease-free state.** The state $(1, 0, 0, 0)$, in which everyone is susceptible.

Source: introduced here. -/
def diseaseFree (n : ℕ) : State n := (1, 0, 0, 0)

/-- **Endemic equilibrium.** An equilibrium of the model in the simplex $\Omega$ with a positive
infectious fraction $I$. Reading the endemic equilibria as these states is introduced here.

Source: introduced here. -/
def IsEndemicEquilibrium (p : Params n) (x : State n) : Prop :=
  x ∈ simplex n ∧ vectorField p x = 0 ∧ 0 < x.2.2.1

/-- **Lyapunov stability relative to a set.** Every solution of the model on $[0, \infty)$ that
starts in $D$ close enough to $e$ stays within any prescribed distance of $e$; the derivative at
time $0$ is taken from the right.

Source: introduced here. -/
def IsLyapunovStableOn (p : Params n) (D : Set (State n)) (e : State n) : Prop :=
  IsLyapunovStableIn (vectorField p) D e

/-- **Global asymptotic stability relative to a set.** The state $e$ is Lyapunov stable relative
to $D$, and every solution of the model on $[0, \infty)$ that starts in $D$ tends to $e$. The
definition does not require $e$ to lie in $D$. Reading global asymptotic stability in a set this
way is introduced here.

Source: introduced here. -/
def IsGloballyAsymptoticallyStableOn (p : Params n) (D : Set (State n)) (e : State n) : Prop :=
  IsLyapunovStableOn p D e ∧
    ∀ z : ℝ → State n, IsForwardIntegralCurve (vectorField p) z → z 0 ∈ D → Tendsto z atTop (𝓝 e)

/-! ### The exit probabilities -/

/-- **The exit weights add up to one.** The weights $a_i = p_i \prod_{j=1}^{n-1-i} (1 - p_{j+i})$
add up to $1$, because $p_0 = 1$; the $p_i$ may be any real numbers. When every $p_i$ lies in
$[0, 1]$, $a_i$ is the probability that an individual entering the first stage $E_n$ becomes
infectious on leaving the stage $E_{i+1}$.

Source: derived here from the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`. -/
theorem sum_exitProbability (p : Params n) :
    ∑ i, p.prob i * ∏ j ∈ Ioi i, (1 - p.prob j) = 1 := by
  have h := prod_one_sub_ordered' univ p.prob
  rw [prod_eq_zero (mem_univ 0) (by simp [p.prob_zero])] at h
  simp only [filter_lt_eq_Ioi] at h
  linarith

/-! ### The next-generation matrix -/

private lemma rate_add_mu_pos (p : Params n) (k : Fin n) : 0 < p.rate k + p.μ :=
  add_pos_of_pos_of_nonneg (p.rate_pos k) p.μ_nonneg

private lemma gamma_add_mu_pos (p : Params n) : 0 < p.γ + p.μ :=
  add_pos_of_pos_of_nonneg p.γ_pos p.μ_nonneg

private lemma lt_iff_ne_top (k : Fin n) : (k : ℕ) + 1 < n ↔ k ≠ ⊤ := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_top]
  omega

omit [NeZero n] in
private lemma Ioi_eq_insert {k : Fin n} (h : (k : ℕ) + 1 < n) :
    Ioi k = insert (⟨k + 1, h⟩ : Fin n) (Ioi ⟨k + 1, h⟩) := by
  ext j
  simp only [mem_Ioi, mem_insert, Fin.lt_def, Fin.ext_iff]
  omega

omit [NeZero n] in
private lemma Ioi_eq_empty {k : Fin n} (h : ¬ (k : ℕ) + 1 < n) : Ioi k = ∅ := by
  ext j
  simp only [mem_Ioi, Fin.lt_def, Finset.notMem_empty, iff_false, not_lt]
  omega

-- The `E_{k+1}` entry of `V⁻¹` applied to the first stage: the mean time an individual entering
-- `E_n` spends in the stage `E_{k+1}`.
private noncomputable def stageWeight (p : Params n) (k : Fin n) : ℝ :=
  (∏ j ∈ Ioi k, (1 - p.prob j) * p.rate j / (p.rate j + p.μ)) / (p.rate k + p.μ)

-- The `I` entry of the same vector.
private noncomputable def infectiousWeight (p : Params n) : ℝ :=
  (∑ k, p.prob k * p.rate k * stageWeight p k) / (p.γ + p.μ)

private noncomputable def weights (p : Params n) : Fin n ⊕ Unit → ℝ :=
  Sum.elim (stageWeight p) fun _ => infectiousWeight p

private lemma stageWeight_succ (p : Params n) {k : Fin n} (h : (k : ℕ) + 1 < n) :
    (p.rate k + p.μ) * stageWeight p k =
      (1 - p.prob ⟨k + 1, h⟩) * p.rate ⟨k + 1, h⟩ * stageWeight p ⟨k + 1, h⟩ := by
  have h1 := (rate_add_mu_pos p k).ne'
  have h2 := (rate_add_mu_pos p ⟨k + 1, h⟩).ne'
  unfold stageWeight
  rw [Ioi_eq_insert h, prod_insert (by simp)]
  field_simp

private lemma stageWeight_last (p : Params n) {k : Fin n} (h : ¬ (k : ℕ) + 1 < n) :
    (p.rate k + p.μ) * stageWeight p k = 1 := by
  have h1 := (rate_add_mu_pos p k).ne'
  unfold stageWeight
  rw [Ioi_eq_empty h, prod_empty]
  field_simp

private lemma transfers_mulVec_inl (p : Params n) (v : Fin n ⊕ Unit → ℝ) (k : Fin n) :
    (transfers p *ᵥ v) (Sum.inl k) = (p.rate k + p.μ) * v (Sum.inl k) -
      if h : (k : ℕ) + 1 < n then
        (1 - p.prob ⟨k + 1, h⟩) * p.rate ⟨k + 1, h⟩ * v (Sum.inl ⟨k + 1, h⟩) else 0 := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, transfers, of_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  split_ifs with h
  · rw [Fintype.sum_eq_add k ⟨k + 1, h⟩ (by simp [Fin.ext_iff])]
    · simp [Fin.ext_iff]
      ring
    · rintro j ⟨hjk, hjk'⟩
      have : (j : ℕ) ≠ k + 1 := fun hj => hjk' (Fin.ext hj)
      simp [Ne.symm hjk, this]
  · rw [Fintype.sum_eq_single k]
    · simp
    · intro j hjk
      have : (j : ℕ) ≠ k + 1 := by omega
      simp [Ne.symm hjk, this]

private lemma transfers_mulVec_inr (p : Params n) (v : Fin n ⊕ Unit → ℝ) (u : Unit) :
    (transfers p *ᵥ v) (Sum.inr u) =
      (p.γ + p.μ) * v (Sum.inr ()) - ∑ k, p.prob k * p.rate k * v (Sum.inl k) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, transfers, of_apply,
    Finset.univ_unique, Finset.sum_singleton, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma transfers_mulVec_weights (p : Params n) :
    transfers p *ᵥ weights p = Pi.single (Sum.inl ⊤) 1 := by
  ext a
  rcases a with k | u
  · rw [transfers_mulVec_inl]
    simp only [weights, Sum.elim_inl]
    split_ifs with h
    · rw [stageWeight_succ p h, sub_self, Pi.single_eq_of_ne]
      exact fun he => (lt_iff_ne_top k).1 h (Sum.inl_injective he)
    · have hk : k = ⊤ := not_not.1 (mt (lt_iff_ne_top k).2 h)
      rw [stageWeight_last p h, sub_zero, hk, Pi.single_eq_same]
  · rw [transfers_mulVec_inr, Pi.single_eq_of_ne (by simp)]
    simp only [weights, Sum.elim_inr, Sum.elim_inl, infectiousWeight]
    field_simp [(gamma_add_mu_pos p).ne']
    ring

private lemma transfers_mulVec_eq_zero (p : Params n) {v : Fin n ⊕ Unit → ℝ}
    (hv : transfers p *ᵥ v = 0) : v = 0 := by
  have hE : ∀ m : ℕ, ∀ k : Fin n, n - 1 - k = m → v (Sum.inl k) = 0 := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have h : ¬ (k : ℕ) + 1 < n := by omega
      have := congrFun hv (Sum.inl k)
      rw [transfers_mulVec_inl, dite_eq_right h, sub_zero, Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (rate_add_mu_pos p k).ne'
    | succ m ih =>
      intro k hk
      have h : (k : ℕ) + 1 < n := by omega
      have := congrFun hv (Sum.inl k)
      rw [transfers_mulVec_inl, dite_eq_left h, ih ⟨k + 1, h⟩ (by simp; omega), mul_zero, sub_zero,
        Pi.zero_apply] at this
      exact (mul_eq_zero.1 this).resolve_left (rate_add_mu_pos p k).ne'
  have hE' : ∀ k, v (Sum.inl k) = 0 := fun k => hE _ k rfl
  have hI := congrFun hv (Sum.inr ())
  rw [transfers_mulVec_inr, Pi.zero_apply] at hI
  simp only [hE', mul_zero, Finset.sum_const_zero, sub_zero] at hI
  ext a
  rcases a with k | u
  · exact hE' k
  · exact (mul_eq_zero.1 hI).resolve_left (gamma_add_mu_pos p).ne'

private lemma isUnit_det_transfers (p : Params n) : IsUnit (transfers p).det := by
  rw [isUnit_iff_ne_zero, Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨v, hv, h⟩
  exact hv (transfers_mulVec_eq_zero p h)

private lemma inv_transfers_mulVec (p : Params n) :
    (transfers p)⁻¹ *ᵥ Pi.single (Sum.inl ⊤) 1 = weights p := by
  rw [← transfers_mulVec_weights, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_transfers p),
    one_mulVec]

private lemma newInfections_eq (p : Params n) :
    newInfections p = vecMulVec (Pi.single (Sum.inl ⊤) 1)
      (Pi.single (Sum.inr ()) p.β) := by
  ext a b
  rcases a with k | u <;> rcases b with j | w
  · simp [newInfections, vecMulVec_apply]
  · by_cases hk : k = ⊤
    · subst hk
      simp [newInfections, vecMulVec_apply]
    · simp [newInfections, vecMulVec_apply, hk]
  · simp [newInfections, vecMulVec_apply]
  · simp [newInfections, vecMulVec_apply]

private lemma reproductionNumber_eq_abs (p : Params n) :
    reproductionNumber p = |p.β * infectiousWeight p| := by
  have hmap : ∀ (e x : Fin n ⊕ Unit → ℝ), (vecMulVec e x).map (algebraMap ℝ ℂ) =
      vecMulVec (fun i => (e i : ℂ)) fun i => (x i : ℂ) := by
    intro e x
    ext i j
    simp [vecMulVec_apply]
  unfold reproductionNumber R0
  rw [newInfections_eq, vecMulVec_mul, hmap, spectralRadius_vecMulVec]
  have hdot : ((fun i => ((Pi.single (Sum.inr ()) p.β ᵥ* (transfers p)⁻¹) i : ℂ)) ⬝ᵥ
      fun i => ((Pi.single (Sum.inl ⊤) (1 : ℝ) : Fin n ⊕ Unit → ℝ) i : ℂ)) =
      ((p.β * infectiousWeight p : ℝ) : ℂ) := by
    have : (Pi.single (Sum.inr ()) p.β ᵥ* (transfers p)⁻¹) ⬝ᵥ
        Pi.single (Sum.inl ⊤) 1 = p.β * infectiousWeight p := by
      rw [← dotProduct_mulVec, inv_transfers_mulVec, single_dotProduct]
      rfl
    rw [← this]
    simp [dotProduct]
  rw [hdot, ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]

private lemma stageWeight_nonneg (p : Params n) (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin n) : 0 ≤ stageWeight p k := by
  unfold stageWeight
  refine div_nonneg (prod_nonneg fun j _ => div_nonneg ?_ (rate_add_mu_pos p j).le)
    (rate_add_mu_pos p k).le
  exact mul_nonneg (sub_nonneg.2 (hprob j).2) (p.rate_pos j).le

private lemma infectiousWeight_eq (p : Params n) :
    infectiousWeight p = incubationSurvival p / (p.γ + p.μ) := by
  unfold infectiousWeight incubationSurvival
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h1 := (rate_add_mu_pos p k).ne'
  unfold stageWeight
  rw [← insert_Ioi, prod_insert (by simp)]
  have : ∏ j ∈ Ioi k, (1 - p.prob j) * p.rate j / (p.rate j + p.μ) =
      (∏ j ∈ Ioi k, (1 - p.prob j)) * ∏ j ∈ Ioi k, p.rate j / (p.rate j + p.μ) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by ring
  rw [this]
  field_simp

private lemma incubationSurvival_nonneg (p : Params n)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ incubationSurvival p := by
  unfold incubationSurvival
  refine sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hprob i).1
    (prod_nonneg fun j _ => sub_nonneg.2 (hprob j).2)) (prod_nonneg fun j _ => ?_)
  exact div_nonneg (p.rate_pos j).le (rate_add_mu_pos p j).le

/-- **Product formula for the basic reproduction number.** For a contact rate $\beta \ge 0$ and
probabilities $p_i \in [0, 1]$, the spectral radius of the next-generation matrix is
$R_0 = \frac{\beta}{\gamma + \mu} \sum_{i=0}^{n-1} a_i
\prod_{k=1}^{n-i} \frac{\lambda_{n+1-k}}{\lambda_{n+1-k} + \mu}$ with
$a_i = p_i \prod_{j=1}^{n-1-i} (1 - p_{j+i})$. Assuming $\beta \ge 0$ and $p_i \in [0, 1]$ is
introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 3) (not read; unverified). -/
theorem reproductionNumber_eq (p : Params n) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) :
    reproductionNumber p = p.β / (p.γ + p.μ) * incubationSurvival p := by
  rw [reproductionNumber_eq_abs, infectiousWeight_eq, abs_of_nonneg (mul_nonneg hβ
    (div_nonneg (incubationSurvival_nonneg p hprob) (gamma_add_mu_pos p).le))]
  ring

/-- **Basic reproduction number without births and deaths.** If $\mu = 0$, then
$R_0 = \beta / \gamma$, for a contact rate $\beta \ge 0$ and probabilities $p_i \in [0, 1]$.
Assuming $\beta \ge 0$ and $p_i \in [0, 1]$ is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 3) (not read; unverified). -/
theorem reproductionNumber_eq_div_of_mu_eq_zero (p : Params n) (hμ : p.μ = 0) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) :
    reproductionNumber p = p.β / p.γ := by
  have h1 : incubationSurvival p = 1 := by
    refine Eq.trans ?_ (sum_exitProbability p)
    unfold incubationSurvival
    refine sum_congr rfl fun i _ => ?_
    have h2 : ∏ j ∈ Ici i, p.rate j / (p.rate j + p.μ) = 1 :=
      prod_eq_one fun j _ => by rw [hμ, add_zero, div_self (p.rate_pos j).ne']
    rw [h2, mul_one]
  rw [reproductionNumber_eq p hβ hprob, h1, hμ, add_zero, mul_one]

/-! ### Equilibria -/

omit [NeZero n] in
/-- **The disease-free state lies in the simplex.** The state $(1, 0, 0, 0)$ lies in $\Omega$.

Source: derived here. -/
theorem diseaseFree_mem_simplex : diseaseFree n ∈ simplex n := by
  simp [diseaseFree, simplex]

/-- **The disease-free equilibrium.** The disease-free state $(1, 0, 0, 0)$ is an equilibrium of
the model.

Source: derived here from the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`. -/
theorem vectorField_diseaseFree (p : Params n) : vectorField p (diseaseFree n) = 0 := by
  ext <;> simp [vectorField, diseaseFree]

-- The total population `N = S + ∑ E + I + R` changes at rate `μ (1 - N)`: the transfers between
-- compartments cancel, the last stage passing everyone on to `I` (`p_0 = 1`).
private lemma total_vectorField (p : Params n) (x : State n) :
    (vectorField p x).1 + ∑ i, (vectorField p x).2.1 i + (vectorField p x).2.2.1 +
      (vectorField p x).2.2.2 = p.μ - p.μ * (x.1 + ∑ i, x.2.1 i + x.2.2.1 + x.2.2.2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hin : ∑ i : Fin (m + 1), (if h : (i : ℕ) + 1 < m + 1 then
      (1 - p.prob ⟨i + 1, h⟩) * p.rate ⟨i + 1, h⟩ * x.2.1 ⟨i + 1, h⟩
      else p.β * x.1 * x.2.2.1) = ∑ i, (1 - p.prob i) * p.rate i * x.2.1 i -
        (1 - p.prob 0) * p.rate 0 * x.2.1 0 + p.β * x.1 * x.2.2.1 := by
    rw [Fin.sum_univ_castSucc,
      Fin.sum_univ_succ (f := fun i => (1 - p.prob i) * p.rate i * x.2.1 i),
      dite_eq_right (by simp)]
    have h : ∀ k : Fin m, (if h : ((Fin.castSucc k : Fin (m + 1)) : ℕ) + 1 < m + 1 then
        (1 - p.prob ⟨_, h⟩) * p.rate ⟨_, h⟩ * x.2.1 ⟨_, h⟩ else p.β * x.1 * x.2.2.1) =
        (1 - p.prob k.succ) * p.rate k.succ * x.2.1 k.succ := fun k => by
      rw [dite_eq_left (by simp)]
      rfl
    rw [Finset.sum_congr rfl fun k _ => h k]
    ring
  have hcancel : ∑ i, (1 - p.prob i) * p.rate i * x.2.1 i - ∑ i, p.rate i * x.2.1 i +
      ∑ i, p.prob i * p.rate i * x.2.1 i = 0 := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by ring
  simp only [vectorField, sum_sub_distrib, hin, add_mul, sum_add_distrib, ← mul_sum, p.prob_zero]
  linear_combination hcancel

-- At an equilibrium the infected compartments are the new infections `β S I` times `V⁻¹` applied
-- to the first stage.
private lemma infected_eq (p : Params n) {x : State n} (hx : vectorField p x = 0) :
    Sum.elim x.2.1 (fun _ => x.2.2.1) = (p.β * x.1 * x.2.2.1) • weights p := by
  have hV : transfers p *ᵥ Sum.elim x.2.1 (fun _ => x.2.2.1) =
      (p.β * x.1 * x.2.2.1) • Pi.single (Sum.inl ⊤) 1 := by
    ext a
    rcases a with k | u
    · have hk := congrArg (fun z : State n => z.2.1 k) hx
      simp only [vectorField, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply] at hk
      rw [transfers_mulVec_inl, Pi.smul_apply, smul_eq_mul]
      simp only [Sum.elim_inl]
      split_ifs at hk ⊢ with h
      · rw [Pi.single_eq_of_ne fun he => (lt_iff_ne_top k).1 h (Sum.inl_injective he)]
        linarith
      · obtain rfl : k = ⊤ := not_not.1 (mt (lt_iff_ne_top k).2 h)
        rw [Pi.single_eq_same]
        linarith
    · have hI := congrArg (fun z : State n => z.2.2.1) hx
      simp only [vectorField, Prod.snd_zero, Prod.fst_zero] at hI
      rw [transfers_mulVec_inr, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (by simp)]
      simp only [Sum.elim_inl, Sum.elim_inr]
      linarith
  rw [← inv_transfers_mulVec, ← mulVec_smul, ← hV, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_det_transfers p), one_mulVec]

private lemma infectiousWeight_nonneg (p : Params n) (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ infectiousWeight p := by
  rw [infectiousWeight_eq]
  exact div_nonneg (incubationSurvival_nonneg p hprob) (gamma_add_mu_pos p).le

private lemma reproductionNumber_eq_mul (p : Params n) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) :
    reproductionNumber p = p.β * infectiousWeight p := by
  rw [reproductionNumber_eq_abs, abs_of_nonneg (mul_nonneg hβ (infectiousWeight_nonneg p hprob))]

private lemma stage_eq (p : Params n) {x : State n} (hx : vectorField p x = 0) (k : Fin n) :
    x.2.1 k = p.β * x.1 * x.2.2.1 * stageWeight p k := by
  simpa [weights] using congrFun (infected_eq p hx) (Sum.inl k)

private lemma infectious_eq (p : Params n) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) {x : State n} (hx : vectorField p x = 0) :
    x.2.2.1 = reproductionNumber p * x.1 * x.2.2.1 := by
  have h := congrFun (infected_eq p hx) (Sum.inr ())
  simp only [Sum.elim_inr, Pi.smul_apply, weights, smul_eq_mul] at h
  rw [reproductionNumber_eq_mul p hβ hprob]
  linear_combination h

private lemma beta_pos_of_reproductionNumber_pos (p : Params n) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) (hR : 0 < reproductionNumber p) : 0 < p.β := by
  rcases hβ.lt_or_eq with h | h
  · exact h
  · rw [reproductionNumber_eq_mul p hβ hprob, ← h, zero_mul] at hR
    exact absurd hR (lt_irrefl 0)

-- An endemic equilibrium has `R₀ S = 1`.
private lemma reproductionNumber_mul_eq_one (p : Params n) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) {x : State n} (hx : IsEndemicEquilibrium p x) :
    reproductionNumber p * x.1 = 1 := by
  have h := infectious_eq p hβ hprob hx.2.1
  have h' : (reproductionNumber p * x.1 - 1) * x.2.2.1 = 0 := by linear_combination -h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hx.2.2.ne')

/-- **No endemic equilibrium below the threshold.** If $R_0 \le 1$, the model has no endemic
equilibrium, for a contact rate $\beta \ge 0$ and probabilities $p_i \in [0, 1]$. Assuming
$\beta \ge 0$ and $p_i \in [0, 1]$ is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 4: Theorems 1–3) (not read; unverified). -/
theorem not_isEndemicEquilibrium (p : Params n) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) (hR : reproductionNumber p ≤ 1) (x : State n) :
    ¬ IsEndemicEquilibrium p x := by
  intro hx
  have hRS := reproductionNumber_mul_eq_one p hβ hprob hx
  have hS0 : 0 ≤ x.1 := hx.1.1
  have hS : 1 ≤ x.1 := by nlinarith
  have hRpos : 0 < reproductionNumber p := by
    by_contra h
    nlinarith
  have hβpos := beta_pos_of_reproductionNumber_pos p hβ hprob hRpos
  have hSeq := congrArg Prod.fst hx.2.1
  simp only [vectorField, Prod.fst_zero] at hSeq
  nlinarith [p.μ_nonneg, mul_pos (mul_pos hβpos (lt_of_lt_of_le one_pos hS)) hx.2.2]

-- The endemic state: `S = 1 / R₀`, `I = μ (R₀ - 1) / β`, the stages from `β S I`, `R = γ I / μ`.
private noncomputable def endemicState (p : Params n) : State n :=
  let S := 1 / reproductionNumber p
  let I := p.μ * (reproductionNumber p - 1) / p.β
  (S, fun k => p.β * S * I * stageWeight p k, I, p.γ * I / p.μ)

private lemma eq_endemicState (p : Params n) (hμ : 0 < p.μ) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) {x : State n} (hx : IsEndemicEquilibrium p x) :
    x = endemicState p := by
  have hRS := reproductionNumber_mul_eq_one p hβ hprob hx
  have hR0 : reproductionNumber p ≠ 0 := left_ne_zero_of_mul_eq_one hRS
  have hS : x.1 = 1 / reproductionNumber p := by
    field_simp
    linarith
  have hRpos : 0 < reproductionNumber p := by
    rcases lt_or_gt_of_ne hR0 with h | h
    · nlinarith [hx.1.1]
    · exact h
  have hβpos := beta_pos_of_reproductionNumber_pos p hβ hprob hRpos
  have hSeq := congrArg Prod.fst hx.2.1
  simp only [vectorField, Prod.fst_zero] at hSeq
  have hI : x.2.2.1 = p.μ * (reproductionNumber p - 1) / p.β := by
    rw [hS] at hSeq
    field_simp at hSeq ⊢
    linear_combination -hSeq
  have hReq := congrArg (fun z : State n => z.2.2.2) hx.2.1
  simp only [vectorField, Prod.snd_zero] at hReq
  have hRc : x.2.2.2 = p.γ * x.2.2.1 / p.μ := by
    field_simp
    linarith
  obtain ⟨S, E, I, R⟩ := x
  simp only at hS hI hRc
  have hE : E = fun k => p.β * S * I * stageWeight p k := funext (stage_eq p hx.2.1)
  simp only [endemicState, Prod.mk.injEq]
  exact ⟨hS, by rw [hE, hS, hI], hI, by rw [hRc, hI]⟩

private lemma isEndemicEquilibrium_endemicState (p : Params n) (hμ : 0 < p.μ) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) (hR : 1 < reproductionNumber p) :
    IsEndemicEquilibrium p (endemicState p) := by
  have hRpos : 0 < reproductionNumber p := by linarith
  have hβpos := beta_pos_of_reproductionNumber_pos p hβ hprob hRpos
  have hI : 0 < p.μ * (reproductionNumber p - 1) / p.β :=
    div_pos (mul_pos hμ (by linarith)) hβpos
  have hRu := reproductionNumber_eq_mul p hβ hprob
  have hzero : vectorField p (endemicState p) = 0 := by
    ext
    · simp only [vectorField, endemicState, Prod.fst_zero]
      field_simp
      ring
    · rename_i k
      simp only [vectorField, endemicState, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]
      split_ifs with h
      · linear_combination (-(p.β * (1 / reproductionNumber p) *
          (p.μ * (reproductionNumber p - 1) / p.β))) * stageWeight_succ p h
      · linear_combination (-(p.β * (1 / reproductionNumber p) *
          (p.μ * (reproductionNumber p - 1) / p.β))) * stageWeight_last p h
    · simp only [vectorField, endemicState, Prod.snd_zero, Prod.fst_zero]
      have hw : ∑ k, p.prob k * p.rate k * stageWeight p k =
          (p.γ + p.μ) * infectiousWeight p := by
        unfold infectiousWeight
        field_simp [(gamma_add_mu_pos p).ne']
      have : ∑ k, p.prob k * p.rate k * (p.β * (1 / reproductionNumber p) *
          (p.μ * (reproductionNumber p - 1) / p.β) * stageWeight p k) =
          (p.β * (1 / reproductionNumber p) * (p.μ * (reproductionNumber p - 1) / p.β)) *
            ∑ k, p.prob k * p.rate k * stageWeight p k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by ring
      rw [this, hw]
      field_simp
      rw [hRu]
      ring
    · simp only [vectorField, endemicState, Prod.snd_zero]
      field_simp
      ring
  refine ⟨⟨?_, fun k => ?_, hI.le, ?_, ?_⟩, hzero, hI⟩
  · exact div_nonneg zero_le_one hRpos.le
  · exact mul_nonneg (mul_nonneg (mul_nonneg hβ (div_nonneg zero_le_one hRpos.le)) hI.le)
      (stageWeight_nonneg p hprob k)
  · exact div_nonneg (mul_nonneg p.γ_pos.le hI.le) hμ.le
  · have h := total_vectorField p (endemicState p)
    rw [hzero] at h
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, sum_const_zero, add_zero] at h
    have : p.μ * (1 - ((endemicState p).1 + ∑ i, (endemicState p).2.1 i + (endemicState p).2.2.1 +
        (endemicState p).2.2.2)) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left hμ.ne']

/-- **A unique endemic equilibrium above the threshold.** If $R_0 > 1$, the model has exactly one
endemic equilibrium, for $\mu > 0$, a contact rate $\beta \ge 0$ and probabilities
$p_i \in [0, 1]$. Assuming $\mu > 0$, $\beta \ge 0$ and $p_i \in [0, 1]$ is introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 4: Theorems 1–3) (not read; unverified). -/
theorem existsUnique_isEndemicEquilibrium (p : Params n) (hμ : 0 < p.μ) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) (hR : 1 < reproductionNumber p) :
    ∃! x, IsEndemicEquilibrium p x :=
  ⟨endemicState p, isEndemicEquilibrium_endemicState p hμ hβ hprob hR,
    fun _ hx => eq_endemicState p hμ hβ hprob hx⟩

end Domains.Biology.Epidemiology.CoxianIncubationSEIR
