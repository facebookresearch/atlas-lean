/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SpatialTransmission
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Independence.Blocks

/-!
# Discrete-time likelihood for a spatial transmission kernel

Units at given pairwise distances are observed day by day, on the days `1, 2, …`: which of them
are infectious, and what becomes of each. An infectious unit exerts on a susceptible one a daily
hazard that depends on their distance through a kernel with an unknown parameter. The
log-likelihood of the parameter takes its values in the extended reals, since an infection on a
day without any force of infection has probability zero.

`log_measure_fates_eq_logLikelihood` derives the formula from independent daily infection trials,
and `exp_neg_cumulativeForce_of_single_source` compares one infectious unit with
`unitLevelReproduction`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace Domains.Biology.Epidemiology.SpatialTransmission

/-- **Fate of a unit.** The observed fate of a unit is one of three: it is infected on a day $t$, it
is culled on a day $t$ without having been infected, or it is neither infected nor culled by the
end of observation. The days are natural numbers. -/
inductive Fate where
  /-- The unit is infected on day `t`. -/
  | infected (t : ℕ)
  /-- The unit is culled on day `t`, uninfected. -/
  | culled (t : ℕ)
  /-- The unit is neither infected nor culled by the end of observation. -/
  | uninfected

variable {ι Θ : Type*} [DecidableEq ι]

/-- **Force of infection on a unit.** Consider units whose equality is decidable, finitely or
infinitely many. Let $r_{ij}$ be the distances between them, let the kernel $h$ give the daily
hazard that an infectious unit exerts at a distance, and let $I_t$ be the finite set of the units
that are infectious on day $t$. The force of infection on unit $i$ on day $t$ is
$\lambda_i(t) = \sum_{j \in I_t, j \ne i} h(r_{ij})$. The definition takes any real numbers $r_{ij}$
and any real function $h$.

Source: G. J. Boender, T. J. Hagenaars, A. Bouma, G. Nodelijk, A. R. W. Elbers, M. C. M. de Jong, M.
van Boven, "Risk maps for the spread of highly pathogenic avian influenza in poultry", *PLoS
Computational Biology* 3(4) (2007) e71, Methods, "Parameter Estimation" (Equations 7–11),
<https://doi.org/10.1371/journal.pcbi.0030071> (PMC1853123). -/
def forceOfInfection (r : ι → ι → ℝ) (h : ℝ → ℝ) (I : ℕ → Finset ι) (i : ι) (t : ℕ) : ℝ :=
  ∑ j ∈ (I t).erase i, h (r i j)

/-- **Cumulative force of infection on a unit.** Consider units whose equality is decidable,
finitely or infinitely many. The cumulative force of infection on unit $i$ through day $t$ is
$\Lambda_i(t) = \sum_{s = 1}^{t} \lambda_i(s)$, the sum of the forces of infection $\lambda_i(s)$ on
$i$ on the days $1, \dots, t$. So $\Lambda_i(0) = 0$.

Source: G. J. Boender, T. J. Hagenaars, A. Bouma, G. Nodelijk, A. R. W. Elbers, M. C. M. de Jong, M.
van Boven, "Risk maps for the spread of highly pathogenic avian influenza in poultry", *PLoS
Computational Biology* 3(4) (2007) e71, Methods, "Parameter Estimation" (Equations 7–11),
<https://doi.org/10.1371/journal.pcbi.0030071> (PMC1853123). -/
def cumulativeForce (r : ι → ι → ℝ) (h : ℝ → ℝ) (I : ℕ → Finset ι) (i : ι) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 t, forceOfInfection r h I i s

/-- **Log-likelihood of a spatial transmission kernel.** For finitely many units, whose equality is
decidable, and a family of kernels $h_\theta$, let $\lambda_i(t)$ and $\Lambda_i(t)$ be the force of
infection of $h_\theta$ on unit $i$ on day $t$ and its cumulative force through day $t$. The
log-likelihood of $\theta$ is the sum over the units $i$ of
$\log(1 - e^{-\lambda_i(t)}) - \Lambda_i(t - 1)$ if $i$ is infected on day $t$, of
$-\Lambda_i(t - 1)$ if $i$ is culled on day $t$, and of $-\Lambda_i(t_{\mathrm{end}} - 1)$ if $i$ is
neither infected nor culled by the end of observation on day $t_{\mathrm{end}}$. It is an extended
real number, with $\log x = -\infty$ for $x \le 0$, and $\Lambda_i(t - 1)$ is $0$ for $t = 0$.

Source: G. J. Boender, T. J. Hagenaars, A. Bouma, G. Nodelijk, A. R. W. Elbers, M. C. M. de Jong, M.
van Boven, "Risk maps for the spread of highly pathogenic avian influenza in poultry", *PLoS
Computational Biology* 3(4) (2007) e71, Methods, "Parameter Estimation" (Equations 7–11),
<https://doi.org/10.1371/journal.pcbi.0030071> (PMC1853123). -/
def logLikelihood [Fintype ι] (r : ι → ι → ℝ) (h : Θ → ℝ → ℝ) (I : ℕ → Finset ι) (tEnd : ℕ)
    (fate : ι → Fate) (θ : Θ) : EReal :=
  ∑ i, match fate i with
    | .infected t =>
      ENNReal.log (ENNReal.ofReal (1 - Real.exp (-forceOfInfection r (h θ) I i t))) -
        (cumulativeForce r (h θ) I i (t - 1) : ℝ)
    | .culled t => ((-cumulativeForce r (h θ) I i (t - 1) : ℝ) : EReal)
    | .uninfected => ((-cumulativeForce r (h θ) I i (tEnd - 1) : ℝ) : EReal)

omit [DecidableEq ι] in
/-- **Event of a fate under daily infection trials.** Let $A_{i,s}$ be the event that unit $i$ is
infected on day $s$ if it is still susceptible then. The fate of being infected on day $t$ is the
event that $A_{i,t}$ occurs and that no $A_{i,s}$ with $1 \le s < t$ does. The fate of being culled
on day $t$ is the event that no $A_{i,s}$ with $1 \le s < t$ occurs, and so is the fate of being
neither infected nor culled when observation ends on day $t$. -/
def fateEvent {Ω : Type*} (A : ι → ℕ → Set Ω) (tEnd : ℕ) (i : ι) : Fate → Set Ω
  | .infected t => (⋂ s ∈ Finset.Ico 1 t, (A i s)ᶜ) ∩ A i t
  | .culled t => ⋂ s ∈ Finset.Ico 1 t, (A i s)ᶜ
  | .uninfected => ⋂ s ∈ Finset.Ico 1 tEnd, (A i s)ᶜ

section Trials

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {A : ι → ℕ → Set Ω}
  {r : ι → ι → ℝ} {I : ℕ → Finset ι}

omit [DecidableEq ι] in
private lemma measure_escape (hind : iIndepSet (fun p : ι × ℕ => A p.1 p.2) μ) (i : ι) (t : ℕ) :
    μ (⋂ s ∈ Finset.Ico 1 t, (A i s)ᶜ) = ∏ s ∈ Finset.Ico 1 t, μ (A i s)ᶜ ∧
      μ ((⋂ s ∈ Finset.Ico 1 t, (A i s)ᶜ) ∩ A i t) =
        (∏ s ∈ Finset.Ico 1 t, μ (A i s)ᶜ) * μ (A i t) := by
  classical
  have h : iIndepSet (A i) μ := hind.precomp (g := fun s => (i, s)) (Prod.mk_right_injective i)
  have hc (s) : MeasurableSet[MeasurableSpace.generateFrom {A i s}] (A i s)ᶜ :=
    (MeasurableSpace.measurableSet_generateFrom rfl).compl
  refine ⟨(iIndepSet_iff _ _).1 h _ fun s _ => hc s, ?_⟩
  have := (iIndepSet_iff _ _).1 h (insert t (Finset.Ico 1 t))
    (f := fun s => if s = t then A i s else (A i s)ᶜ) fun s _ => by
      split
      · exact MeasurableSpace.measurableSet_generateFrom rfl
      · exact hc s
  have hne {s} (hs : s ∈ Finset.Ico 1 t) : s ≠ t := (Finset.mem_Ico.1 hs).2.ne
  rw [Finset.set_biInter_insert, Finset.prod_insert (by simp), ite_eq_left rfl, Set.inter_comm,
    mul_comm] at this
  convert this using 2
  · congr 1
    exact Set.iInter₂_congr fun s hs => (ite_eq_right (hne hs)).symm
  · exact Finset.prod_congr rfl fun s hs => by rw [ite_eq_right (hne hs)]

variable {h : ℝ → ℝ}

private lemma prod_measure_compl [IsProbabilityMeasure μ] (hA : ∀ i s, MeasurableSet (A i s))
    (hq : ∀ i s, μ.real (A i s) = 1 - Real.exp (-forceOfInfection r h I i s)) (i : ι) (t : ℕ) :
    ∏ s ∈ Finset.Ico 1 t, μ (A i s)ᶜ =
      ENNReal.ofReal (Real.exp (-cumulativeForce r h I i (t - 1))) := by
  have hI : Finset.Icc 1 (t - 1) = Finset.Ico 1 t := by
    ext
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [cumulativeForce, hI, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← ofReal_measureReal, probReal_compl_eq_one_sub (hA i s), hq, sub_sub_cancel]

/-- **Probability of remaining uninfected.** Consider units whose equality is decidable, finitely or
infinitely many. On a probability space, let $A_{i,s}$ be measurable events, one for each unit $i$
and each day $s \in \mathbb{N}$, where $A_{i,s}$ is the event that $i$ is infected on day $s$ if it
is still susceptible then. Suppose that these events are jointly independent, across all units and
all days, and that $A_{i,s}$ has the probability $1 - e^{-\lambda_i(s)}$, where $\lambda_i(s)$ is
the force of infection on $i$ on day $s$. Then unit $i$ remains uninfected through day $t$, that is,
no $A_{i,s}$ with $1 \le s \le t$ occurs, with probability $e^{-\Lambda_i(t)}$, where $\Lambda_i(t)$
is the cumulative force through day $t$. -/
theorem measureReal_uninfected_through (hA : ∀ i s, MeasurableSet (A i s))
    (hind : iIndepSet (fun p : ι × ℕ => A p.1 p.2) μ)
    (hq : ∀ i s, μ.real (A i s) = 1 - Real.exp (-forceOfInfection r h I i s)) (i : ι) (t : ℕ) :
    μ.real (⋂ s ∈ Finset.Icc 1 t, (A i s)ᶜ) = Real.exp (-cumulativeForce r h I i t) := by
  have := hind.isProbabilityMeasure
  have hI : Finset.Icc 1 t = Finset.Ico 1 (t + 1) := by
    ext
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [measureReal_def, hI, (measure_escape hind i (t + 1)).1, prod_measure_compl hA hq,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Nat.add_sub_cancel]

private lemma log_prod {α : Type*} (s : Finset α) (f : α → ENNReal) :
    ENNReal.log (∏ i ∈ s, f i) = ∑ i ∈ s, ENNReal.log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ENNReal.log_mul_add, ih]

omit [DecidableEq ι] in
private lemma measurableSet_fateEvent (tEnd : ℕ) (i : ι) (f : Fate) :
    MeasurableSet[MeasurableSpace.generateFrom
      ((fun p : ι × ℕ => A p.1 p.2) '' (Prod.fst ⁻¹' {i}))] (fateEvent A tEnd i f) := by
  have h (s) : MeasurableSet[MeasurableSpace.generateFrom
      ((fun p : ι × ℕ => A p.1 p.2) '' (Prod.fst ⁻¹' {i}))] (A i s) :=
    MeasurableSpace.measurableSet_generateFrom ⟨(i, s), rfl, rfl⟩
  have hc (t) := Finset.measurableSet_biInter (Finset.Ico 1 t) fun s _ => (h s).compl
  cases f with
  | infected t => exact (hc t).inter (h t)
  | culled t => exact hc t
  | uninfected => exact hc tEnd

/-- **The log-likelihood is the logarithm of the probability of the observed fates.** Let there be
finitely many units, whose equality is decidable. On a probability space, let $A_{i,s}$ be
measurable events, one for each unit $i$ and each day $s \in \mathbb{N}$, where $A_{i,s}$ is the
event that $i$ is infected on day $s$ if it is still susceptible then. Suppose that these events are
jointly independent, across all units and all days, and that $A_{i,s}$ has the probability
$1 - e^{-\lambda_i(s)}$, where $\lambda_i(s)$ is the force of infection of the kernel $h_\theta$ on
$i$ on day $s$. The infectious units of each day, the end of observation and the fate of every unit
are given, not random. Then the log-likelihood of $\theta$ is the logarithm of the probability of
the intersection, over the units, of the events of their given fates, with $\log 0 = -\infty$. -/
theorem log_measure_fates_eq_logLikelihood [Fintype ι] {h : Θ → ℝ → ℝ} {θ : Θ}
    (hA : ∀ i s, MeasurableSet (A i s)) (hind : iIndepSet (fun p : ι × ℕ => A p.1 p.2) μ)
    (hq : ∀ i s, μ.real (A i s) = 1 - Real.exp (-forceOfInfection r (h θ) I i s))
    (tEnd : ℕ) (fate : ι → Fate) :
    ENNReal.log (μ (⋂ i, fateEvent A tEnd i (fate i))) = logLikelihood r h I tEnd fate θ := by
  have := hind.isProbabilityMeasure
  have hD := (iIndepSet_iff _ _).1 (hind.iIndepSet_of_measurableSet_generateFrom
    (fun p => hA p.1 p.2) Prod.fst fun i => measurableSet_fateEvent tEnd i (fate i)) Finset.univ
    fun i _ => MeasurableSpace.measurableSet_generateFrom rfl
  simp only [Finset.mem_univ, Set.iInter_true] at hD
  have hlog (i t) : ENNReal.log (∏ s ∈ Finset.Ico 1 t, μ (A i s)ᶜ) =
      ((-cumulativeForce r (h θ) I i (t - 1) : ℝ) : EReal) := by
    rw [prod_measure_compl hA hq, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  rw [hD, log_prod, logLikelihood]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases fate i with
  | infected t =>
    rw [fateEvent, (measure_escape hind i t).2, ENNReal.log_mul_add, hlog, add_comm,
      ← ofReal_measureReal, hq, EReal.coe_neg, ← sub_eq_add_neg]
  | culled t => rw [fateEvent, (measure_escape hind i t).1, hlog]
  | uninfected => rw [fateEvent, (measure_escape hind i tEnd).1, hlog]

end Trials

/-- **Escape from a single infectious unit.** Let units lie at points $x_1, \dots, x_n$ of the plane
and let the kernel $h$ be nonnegative at nonnegative distances. If a unit $j \ne i$ is the only
infectious unit on the days $1, \dots, T$, where $T \ge 1$, then the cumulative force of infection
on $i$ satisfies $e^{-\Lambda_i(T)} = 1 - p$, where $p$ is the probability that $j$ infects $i$ in
the model of the unit-level reproduction number with an infectious period of length $T$: that a
unit exponential clock is at most $h(|x_i - x_j|) T$. -/
theorem exp_neg_cumulativeForce_of_single_source {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    {i j : Fin n} (hij : j ≠ i) {h : ℝ → ℝ} (hh : ∀ d, 0 ≤ d → 0 ≤ h d) {T : ℕ} (hT : 0 < T)
    {I : ℕ → Finset (Fin n)} (hI : ∀ s ∈ Finset.Icc 1 T, I s = {j}) :
    Real.exp (-cumulativeForce (fun a b => dist (x a) (x b)) h I i T) =
      1 - (Measure.pi fun _ : Fin n => expMeasure 1).real
        {w | w j ≤ h (dist (x i) (x j)) * T} := by
  have hp := (unitLevelReproduction x i h hh T (Nat.cast_pos.2 hT)).1 j
    (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩) T (Nat.cast_nonneg T)
  have hf : ∀ s ∈ Finset.Icc 1 T,
      forceOfInfection (fun a b => dist (x a) (x b)) h I i s = h (dist (x i) (x j)) := by
    intro s hs
    rw [forceOfInfection, hI s hs, Finset.erase_eq_of_notMem (by simpa using hij.symm),
      Finset.sum_singleton]
  rw [hp, cumulativeForce, Finset.sum_congr rfl hf]
  simp [mul_comm]

end Domains.Biology.Epidemiology.SpatialTransmission
