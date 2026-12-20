/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.MarkovChain.AbelResolvent

/-!
# Finite-state semi-Markov jump processes and trajectory relative entropy

Transition-time densities specify a joint law for the next state and its waiting time. Their
integrals give the embedded jump chain. In stationarity, time averages weight the visit law by the
mean residence time. The trajectory log-likelihood compares conditional path densities, with the
reversed path conditioned on the reversal of the last forward jump, not the first.

Source: I. A. Martínez, G. Bisker, J. M. Horowitz and J. M. R. Parrondo, *Inferring broken detailed
balance in the absence of observable currents*, Nature Communications 10 (2019), 3542,
[doi:10.1038/s41467-019-11051-w](https://doi.org/10.1038/s41467-019-11051-w), Eqs. (14)–(20)
and (33)–(41).
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Domains.Biology.Biophysics

namespace SemiMarkovJumpProcess

/-- Lebesgue measure on the strictly positive waiting times $(0, \infty)$. -/
def waitingTimeMeasure : Measure (Ioi (0 : ℝ)) :=
  volume.comap Subtype.val

end SemiMarkovJumpProcess

open SemiMarkovJumpProcess (waitingTimeMeasure)

/-- A finite-state semi-Markov jump process on a set of at least two states specifies measurable
nonnegative densities $\psi_{\beta\alpha}(t)$ at strictly positive times for the jump from
$\alpha$ to $\beta$, with no self-jumps. The matrix $p_{\beta\alpha}=\int\psi_{\beta\alpha}$
is irreducible and column stochastic, and the means $\int t\sum_\beta\psi_{\beta\alpha}(t)\,dt$
are finite and strictly positive. Integrability of each density records finiteness of its integral,
which is implicit in the column normalization.

Source: Martínez, Bisker, Horowitz and Parrondo (2019), Eqs. (14)–(16). -/
structure SemiMarkovJumpProcess (S : Type*) [Fintype S] where
  /-- The state space has at least two states. -/
  card_ge_two : 2 ≤ Fintype.card S
  /-- The transition-time density, with destination first and origin second. -/
  density : S → S → Ioi (0 : ℝ) → ℝ≥0
  /-- Every transition-time density is measurable. -/
  measurable_density : ∀ b a, Measurable (density b a)
  /-- The density for a self-jump is zero at every positive time. -/
  density_self : ∀ a t, density a a t = 0
  /-- Each density has finite mass. -/
  integrable_density : ∀ b a, Integrable (fun t => (density b a t : ℝ)) waitingTimeMeasure
  /-- The total probability of leaving any given state is one. -/
  sum_integral_density : ∀ a, (∑ b, ∫ t, (density b a t : ℝ) ∂waitingTimeMeasure) = 1
  /-- The first moment of the residence-time density is finite and positive at every state. -/
  finite_pos_mean : ∀ a,
    Integrable (fun t : Ioi (0 : ℝ) => (t : ℝ) * ∑ b, (density b a t : ℝ)) waitingTimeMeasure ∧
    0 < ∫ t : Ioi (0 : ℝ), (t : ℝ) * ∑ b, (density b a t : ℝ) ∂waitingTimeMeasure
  /-- The jump matrix formed by integrating the densities is irreducible. -/
  irreducible : (Matrix.of fun b a => ∫ t, (density b a t : ℝ) ∂waitingTimeMeasure).IsIrreducible

namespace SemiMarkovJumpProcess

variable {S : Type*} [Fintype S]

/-- The embedded jump matrix has entry $p_{\beta\alpha}=\int_0^\infty
\psi_{\beta\alpha}(t)\,dt$, with destination first. Source: Martínez et al. (2019), Eq. (14). -/
def jumpMatrix (P : SemiMarkovJumpProcess S) : Matrix S S ℝ :=
  Matrix.of fun b a => ∫ t, (P.density b a t : ℝ) ∂waitingTimeMeasure

/-- The residence-time density at $\alpha$ is $\sum_\beta\psi_{\beta\alpha}(t)$.
Source: Martínez et al. (2019), Eq. (15). -/
def residenceDensity (P : SemiMarkovJumpProcess S) (a : S) (t : Ioi (0 : ℝ)) : ℝ :=
  ∑ b, (P.density b a t : ℝ)

/-- The mean residence time at $\alpha$ is $\int_0^\infty t\,\psi_\alpha(t)\,dt$.
Source: Martínez et al. (2019), Eq. (16). -/
def meanResidenceTime (P : SemiMarkovJumpProcess S) (a : S) : ℝ :=
  ∫ t, (t : ℝ) * P.residenceDensity a t ∂waitingTimeMeasure

/-- For a jump $\alpha\to\beta$ with $p_{\beta\alpha}>0$, the conditional waiting-time density is
$\psi_{\beta\alpha}(t)/p_{\beta\alpha}$. The same Lean formula is total, taking value zero for a
jump of zero probability. Source: Martínez et al. (2019), Eq. (17). -/
def conditionalDensity (P : SemiMarkovJumpProcess S) (b a : S) (t : Ioi (0 : ℝ)) : ℝ≥0 :=
  P.density b a t / (P.jumpMatrix b a).toNNReal

/-- The waiting-time density conditional on a jump of positive probability integrates to one.
Source: Martínez et al. (2019), Eq. (17). -/
theorem integral_conditionalDensity (P : SemiMarkovJumpProcess S) (b a : S)
    (h : 0 < P.jumpMatrix b a) : ∫ t, (P.conditionalDensity b a t : ℝ) ∂waitingTimeMeasure = 1 := by
  simp only [conditionalDensity, NNReal.coe_div, Real.coe_toNNReal _ h.le, integral_div]
  change P.jumpMatrix b a / P.jumpMatrix b a = 1
  exact div_self h.ne'

/-- The embedded jump chain has exactly one stationary probability vector: a nonnegative vector
with sum one fixed by the column-stochastic jump matrix. Source: Martínez et al. (2019), Eq. (18);
existence and uniqueness follow from
`MathlibExt.Probability.AbelResolvent.existsUnique_stationary_of_reachable`. -/
theorem existsUnique_stationaryVisit (P : SemiMarkovJumpProcess S) :
    ∃! R : S → ℝ, (∀ a, 0 ≤ R a) ∧ ∑ a, R a = 1 ∧ P.jumpMatrix *ᵥ R = R := by
  classical
  have hcard : 0 < Fintype.card S := lt_of_lt_of_le (by decide : 0 < 2) P.card_ge_two
  let r : S := Classical.choice (Fintype.card_pos_iff.mp hcard)
  have hcol : P.jumpMatrix ∈ colStochastic ℝ S := mem_colStochastic_iff_sum.mpr
    ⟨P.irreducible.nonneg, P.sum_integral_density⟩
  have hrow : P.jumpMatrixᵀ ∈ rowStochastic ℝ S :=
    transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hcol
  have hirr : P.jumpMatrixᵀ.IsIrreducible := P.irreducible.transpose
  have hreach := (isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr
  simpa only [vecMul_transpose] using
    MathlibExt.Probability.AbelResolvent.existsUnique_stationary_of_reachable hrow (r := r)
      (fun a => let ⟨k, _, hk⟩ := hreach a r; ⟨k, hk⟩)

/-- The stationary visit distribution $R$ is the unique probability vector with $\sum_\alpha
R_\alpha=1$ and $R_\beta=\sum_\alpha p_{\beta\alpha}R_\alpha$ for each $\beta$.
Source: Martínez et al. (2019), Eq. (18). -/
def stationaryVisit (P : SemiMarkovJumpProcess S) : S → ℝ :=
  P.existsUnique_stationaryVisit.exists.choose

/-- The stationary visit distribution is positive, normalized and fixed by the embedded jump
matrix. Source: Martínez et al. (2019), Eq. (18), for stationarity; strict positivity is
derived here from irreducibility. -/
theorem stationaryVisit_spec (P : SemiMarkovJumpProcess S) :
    (∀ a, 0 < P.stationaryVisit a) ∧ ∑ a, P.stationaryVisit a = 1 ∧
      P.jumpMatrix *ᵥ P.stationaryVisit = P.stationaryVisit := by
  classical
  let R := P.stationaryVisit
  obtain ⟨hR0, hR1, hstat⟩ : (∀ a, 0 ≤ R a) ∧ ∑ a, R a = 1 ∧ P.jumpMatrix *ᵥ R = R :=
    P.existsUnique_stationaryVisit.exists.choose_spec
  refine ⟨fun a => ?_, hR1, hstat⟩
  change 0 < R a
  have hirr : P.jumpMatrixᵀ.IsIrreducible := P.irreducible.transpose
  have hreach := (isIrreducible_iff_exists_pow_pos hirr.nonneg).mp hirr
  have hsome : ∃ b ∈ Finset.univ, 0 < R b := by
    apply (Finset.sum_pos_iff_of_nonneg fun b _ => hR0 b).mp
    rw [hR1]
    exact zero_lt_one
  obtain ⟨b, hbmem, hb⟩ := hsome
  obtain ⟨k, _, hk⟩ := hreach b a
  have hrowstat : R ᵥ* P.jumpMatrixᵀ = R := by rwa [vecMul_transpose]
  rw [← MathlibExt.Probability.FiniteMarkovChainConvergence.sum_mul_pow_apply_eq_self
    hrowstat k a]
  exact (mul_pos hb hk).trans_le (Finset.single_le_sum
    (fun i _ => mul_nonneg (hR0 i) (pow_apply_nonneg hirr.nonneg k i a)) hbmem)

/-- The stationary mean step duration $T=\sum_\alpha \tau_\alpha R_\alpha$.
Source: Martínez et al. (2019), following Eq. (19). -/
def meanStepDuration (P : SemiMarkovJumpProcess S) : ℝ :=
  ∑ a, P.meanResidenceTime a * P.stationaryVisit a

/-- The mean step duration $\mathcal T$ is positive. Derived here from $\tau_\alpha>0$ and
$R_\alpha>0$; $\mathcal T$ is defined in the sentence after Eq. (19) of Martínez et al. (2019). -/
theorem meanStepDuration_pos (P : SemiMarkovJumpProcess S) : 0 < P.meanStepDuration := by
  have : Nonempty S := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) P.card_ge_two)
  exact Finset.sum_pos (fun a _ => mul_pos (P.finite_pos_mean a).2 (P.stationaryVisit_spec.1 a))
    Finset.univ_nonempty

/-- The stationary occupancy is $\pi_\alpha=\tau_\alpha R_\alpha/T$.
Source: Martínez et al. (2019), Eq. (19). -/
def occupancy (P : SemiMarkovJumpProcess S) (a : S) : ℝ :=
  P.meanResidenceTime a * P.stationaryVisit a / P.meanStepDuration

/-- The net stationary current per step from $\alpha$ to $\beta$ is
$p_{\beta\alpha}R_\alpha-p_{\alpha\beta}R_\beta$.
Source: Martínez et al. (2019), Eq. (20). -/
def current (P : SemiMarkovJumpProcess S) (b a : S) : ℝ :=
  P.jumpMatrix b a * P.stationaryVisit a - P.jumpMatrix a b * P.stationaryVisit b

/-- A time reversal of the process is an involution $\alpha\mapsto\tilde\alpha$ with
$p_{\beta\alpha}>0$ iff $p_{\tilde\alpha\tilde\beta}>0$. The even states are its fixed points.
Source: Martínez et al. (2019), Eqs. (35)–(36) for the reversal of states. -/
structure TimeReversal (P : SemiMarkovJumpProcess S) where
  /-- Reversal of a state. -/
  reverse : S → S
  /-- Reversing twice fixes every state. -/
  involutive : Function.Involutive reverse
  /-- A jump is allowed iff the reversed jump between the reversed states is allowed. -/
  support : ∀ b a, 0 < P.jumpMatrix b a ↔ 0 < P.jumpMatrix (reverse a) (reverse b)

variable {n : ℕ} {P : SemiMarkovJumpProcess S}

/-- The forward state sequence $(\alpha_1,\ldots,\alpha_{n+1})$ omits $\alpha_0$ from
$x=(\alpha_0,\ldots,\alpha_{n+1})$. Source: Martínez et al. (2019), Eq. (37). -/
def forwardStates (x : Fin (n + 2) → S) : Fin (n + 1) → S :=
  fun i => x i.succ

/-- The reversed state sequence is $(\tilde\alpha_n,\ldots,\tilde\alpha_0)$, omitting
$\tilde\alpha_{n+1}$. Source: Martínez et al. (2019), Eq. (38). -/
def TimeReversal.reversedStates (r : P.TimeReversal) (x : Fin (n + 2) → S) : Fin (n + 1) → S :=
  fun i => r.reverse (x i.rev.castSucc)

/-- The conditional density of the forward trajectory given the initial jump $\alpha_0\to\alpha_1$
is $\prod_{k=1}^n\psi_{\alpha_{k+1},\alpha_k}(t_k)$ for positive times $(t_1,\dots,t_n)$.
Source: Martínez et al. (2019), Eqs. (33)–(34). -/
def forwardDensity (P : SemiMarkovJumpProcess S) (x : Fin (n + 2) → S)
    (t : Fin n → Ioi (0 : ℝ)) : ℝ≥0 :=
  ∏ i, P.density (x i.succ.succ) (x i.castSucc.succ) (t i)

/-- The probability of the forward state sequence conditional on the initial jump is
$\prod_{k=1}^n p_{\alpha_{k+1},\alpha_k}$. Source: Martínez et al. (2019), Eq. (39). -/
def forwardProbability (P : SemiMarkovJumpProcess S) (x : Fin (n + 2) → S) : ℝ :=
  ∏ i : Fin n, P.jumpMatrix (x i.succ.succ) (x i.castSucc.succ)

/-- Given the reversed initial jump $\tilde\alpha_{n+1}\to\tilde\alpha_n$, the reversed sequence
makes the jumps $\tilde\alpha_k\to\tilde\alpha_{k-1}$ in descending order of $k$, retaining time
$t_k$ on each such jump. Its conditional density is
$\prod_{k=1}^n\psi_{\tilde\alpha_{k-1},\tilde\alpha_k}(t_k)$.
Source: Martínez et al. (2019), Eqs. (35)–(36). -/
def TimeReversal.reversedDensity (r : P.TimeReversal) (x : Fin (n + 2) → S)
    (t : Fin n → Ioi (0 : ℝ)) : ℝ≥0 :=
  ∏ i, P.density (r.reverse (x i.castSucc.castSucc)) (r.reverse (x i.castSucc.succ)) (t i)

/-- The conditional probability of the reversed state sequence is
$\prod_{k=1}^n p_{\tilde\alpha_{k-1},\tilde\alpha_k}$.
Source: Martínez et al. (2019), Eq. (40). -/
def TimeReversal.reversedProbability (r : P.TimeReversal) (x : Fin (n + 2) → S) : ℝ :=
  ∏ i : Fin n, P.jumpMatrix (r.reverse (x i.castSucc.castSucc)) (r.reverse (x i.castSucc.succ))

/-- For measurable probability densities $f$ and $g$ on $(0,\infty)$, this is their
Kullback–Leibler divergence $\int f(t)\log(f(t)/g(t))\,dt$, with value $+\infty$ when
$f(t)\,dt$ is not absolutely continuous with respect to $g(t)\,dt$.
Source: Martínez et al. (2019), waiting-time divergence in Eq. (42). -/
def waitingTimeDivergence (f g : Ioi (0 : ℝ) → ℝ≥0) : ℝ≥0∞ :=
  InformationTheory.klDiv (waitingTimeMeasure.withDensity fun t => f t)
    (waitingTimeMeasure.withDensity fun t => g t)

/-- Expected log-ratio of the two conditional $n$-jump densities, averaging over the initial jump
$\alpha_0\to\alpha_1$ with stationary weight $p_{\alpha_1,\alpha_0}R_{\alpha_0}$ and over the
subsequent path with its forward density. The signed expectation uses the difference of the
integrals of its positive and negative parts; positive forward density with zero reverse density
has log-ratio $+\infty$. Source: Martínez et al. (2019), Eq. (41). -/
def TimeReversal.expectedLogRatio (r : P.TimeReversal) (n : ℕ) : EReal :=
  let timeProduct := Measure.pi fun _ : Fin n => waitingTimeMeasure
  ∑ x : Fin (n + 2) → S,
    let q := timeProduct.withDensity fun t =>
      ENNReal.ofReal (P.jumpMatrix (x 1) (x 0) * P.stationaryVisit (x 0)) * P.forwardDensity x t
    let logRatio t := ENNReal.log ((P.forwardDensity x t : ℝ≥0∞) / r.reversedDensity x t)
    ((∫⁻ t, (logRatio t).toENNReal ∂q : ℝ≥0∞) : EReal) -
      ((∫⁻ t, (-logRatio t).toENNReal ∂q : ℝ≥0∞) : EReal)

/-- The per-jump relative entropy is $s$ when the expected trajectory log-ratio divided by $n$
converges to $s$ as $n\to\infty$. The value at $n=0$ does not affect the limit.
Source: Martínez et al. (2019), Eq. (41). -/
def TimeReversal.HasPerJumpRelativeEntropy (r : P.TimeReversal) (s : EReal) : Prop :=
  Tendsto (fun n : ℕ => r.expectedLogRatio n / ((n : ℝ) : EReal)) atTop (𝓝 s)

/-- The per-time relative entropy rate is $v$ when the per-jump limit exists and dividing it by
$T$ gives $v$. Source: Martínez et al. (2019), preceding Eq. (44). -/
def TimeReversal.HasRelativeEntropyRate (r : P.TimeReversal) (v : EReal) : Prop :=
  ∃ s, r.HasPerJumpRelativeEntropy s ∧ v = s / (P.meanStepDuration : EReal)

end SemiMarkovJumpProcess

end Domains.Biology.Biophysics
