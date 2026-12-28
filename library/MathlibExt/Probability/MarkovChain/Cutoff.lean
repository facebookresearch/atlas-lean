/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import MathlibExt.Probability.FiniteTransport
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Cutoff windows and the Peres product condition

We formalize the definitions on the ATLAS page *Cutoff window and the product condition*.
Index `n` here corresponds to chain `n + 1` there. The state space can vary with the index.
The window definition uses additive shifts, not the multiplicative shifts of `HasCutoff`.
We derive the latter for divergent centres and prove the two forms of the product condition
equivalent, including when some mixing times vanish.

The page credits D. A. Levin and Y. Peres, with contributions by E. L. Wilmer,
*Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society (2017),
Chapter 18, §18.1 (not read; unverified), and D. Aldous and P. Diaconis,
*Shuffling cards and stopping times*, Amer. Math. Monthly 93 (1986),
pp. 333–348 (not read; unverified).
-/

@[expose] public section

open Asymptotics Filter Matrix ProbabilityTheory Topology
open MathlibExt.Probability.AbsoluteSpectralGap

namespace MathlibExt.Probability.MarkovMixing

/-- **Finite chain with stationary law.** A row-stochastic matrix $P$ on a finite set and a
probability vector $π$ with $π P = π$. We require irreducibility and aperiodicity in the
form of primitivity: some strictly positive power of $P$ has all entries positive. -/
structure MixingChain (S : Type*) [Fintype S] [DecidableEq S] where
  P : Matrix S S ℝ
  π : S → ℝ
  stochastic : P ∈ rowStochastic ℝ S
  primitive : P.IsPrimitive
  law : FiniteDist.IsDist π
  stationary : π ᵥ* P = π

namespace MixingChain

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (C : MixingChain S)

/-- **Worst-case distance to stationarity.** At integer time $t ≥ 0$ in a finite irreducible
aperiodic chain, maximize the total variation distance from the stationary law over starts:
$\max_x \frac12 \sum_y |P^t(x,y)-π(y)|$. -/
noncomputable def distance (t : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (tvRow (C.P ^ t) C.π)

theorem distance_mem_unitInterval (t : ℕ) : C.distance t ∈ Set.Icc (0 : ℝ) 1 := by
  have ht := pow_mem C.stochastic t
  constructor
  · obtain ⟨x⟩ := ‹Nonempty S›
    exact Finset.le_sup'_of_le _ (Finset.mem_univ x) (FiniteTransport.tvDist_nonneg _ _)
  · refine Finset.sup'_le _ _ fun x _ => ?_
    exact FiniteTransport.tvDist_le_one ⟨ht.1 x, sum_row_of_mem_rowStochastic ht x⟩ C.law

theorem distance_antitone : Antitone C.distance := by
  refine antitone_nat_of_succ_le fun t => Finset.sup'_le _ _ fun x hx => ?_
  exact (PoincareMixing.tvDist_pow_succ_le C.stochastic C.stationary x t).trans
    (Finset.le_sup' (tvRow (C.P ^ t) C.π) hx)

/-- **Total-variation mixing time.** For a finite irreducible aperiodic chain, take the least
integer time $t ≥ 0$ at which the distance from stationarity is at most $ε$ for every start.
The set is nonempty for $ε > 0$; the natural infimum returns zero if the set is empty. -/
noncomputable def mixingTime (ε : ℝ) : ℕ := sInf {t | C.distance t ≤ ε}

theorem mixingTime_isLeast {ε : ℝ} (hε : 0 < ε) :
    IsLeast {t | C.distance t ≤ ε} (C.mixingTime ε) := by
  obtain ⟨A, r, hr, hr', hbound⟩ := FiniteMarkovChainConvergence.exists_tvDist_pow_le
    C.stochastic C.primitive C.law.1 C.law.2 C.stationary
  have hlim : Tendsto (fun t : ℕ => A * r ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul A
  obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  exact ⟨Nat.sInf_mem ⟨t, Finset.sup'_le _ _ fun x _ => (hbound t x).trans ht.le⟩,
    fun _ ht => Nat.sInf_le ht⟩

/-- At tolerance $1/4$ the mixing time of a finite irreducible aperiodic chain is the first
nonnegative integer time satisfying `IsMixedAt` for its transition matrix and stationary law. -/
theorem mixingTime_quarter : IsLeast {t | IsMixedAt C.P C.π t} (C.mixingTime (1 / 4)) := by
  have h (t : ℕ) : C.distance t ≤ 1 / 4 ↔ IsMixedAt C.P C.π t := by
    simp only [distance, Finset.sup'_le_iff, Finset.mem_univ, true_implies, tvRow_eq_tvDist]
    rfl
  simpa only [h] using C.mixingTime_isLeast (show (0 : ℝ) < 1 / 4 by positivity)

end MixingChain

variable {S : ℕ → Type*} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)] [∀ n, Nonempty (S n)]

/-- **Cutoff with window.** For finite irreducible aperiodic chains let $d_n(k)$ be the maximum
over starting states of the total variation distance to stationarity after $k$ steps. For real
centres $t_n$ and widths $w_n$, require $w_n = o(t_n)$ and both iterated limits

$$
\lim_{c\to+\infty}\limsup_{n\to\infty} d_n(\lceil t_n+c w_n\rceil)=0,\qquad
\lim_{c\to-\infty}\liminf_{n\to\infty} d_n(\lfloor t_n+c w_n\rfloor)=1.
$$

The shift parameter $c$ is real. Both roundings take values in the natural numbers, sending
negative arguments to zero.

Source: ATLAS, *Cutoff window and the product condition* (window definition). -/
def HasCutoffWindow (C : ∀ n, MixingChain (S n)) (t w : ℕ → ℝ) : Prop :=
  w =o[atTop] t ∧
    Tendsto (fun c : ℝ => limsup (fun n => (C n).distance ⌈t n + c * w n⌉₊) atTop)
      atTop (𝓝 0) ∧
    Tendsto (fun c : ℝ => liminf (fun n => (C n).distance ⌊t n + c * w n⌋₊) atTop)
      atBot (𝓝 1)

/-- For finite irreducible aperiodic chains, a cutoff window around centres tending to infinity
implies multiplicative cutoff of the worst-case total-variation profiles. Derived here. -/
theorem HasCutoffWindow.hasCutoff {C : ∀ n, MixingChain (S n)} {t w : ℕ → ℝ}
    (h : HasCutoffWindow C t w) (ht : Tendsto t atTop atTop) :
    HasCutoff (fun n => (C n).distance) := by
  obtain ⟨hw, hpos, hneg⟩ := h
  refine ⟨t, ht, fun η hη _ => ?_⟩
  have shifts (c : ℝ) : ∀ᶠ n in atTop,
      (1 - η) * t n ≤ t n + c * w n ∧ t n + c * w n ≤ (1 + η) * t n := by
    filter_upwards [(hw.const_mul_left c).bound hη, ht.eventually (eventually_ge_atTop 0)]
      with n hn htn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg htn, abs_le] at hn
    constructor <;> linarith
  constructor
  · refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le ((C n).distance_mem_unitInterval _).1, fun b hb => ?_⟩
    obtain ⟨c, hc⟩ := (hpos.eventually (gt_mem_nhds hb)).exists
    have he := eventually_lt_of_limsup_lt hc
      (isBoundedUnder_of_eventually_le (a := 1) <|
        Eventually.of_forall fun n => ((C n).distance_mem_unitInterval _).2)
    filter_upwards [shifts c, he] with n hn hd
    exact ((C n).distance_antitone (Nat.ceil_mono hn.2)).trans_lt hd
  · refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun n =>
      ((C n).distance_mem_unitInterval _).2.trans_lt hb⟩
    obtain ⟨c, hc⟩ := (hneg.eventually (lt_mem_nhds ha)).exists
    have he := eventually_lt_of_lt_liminf hc
      (isBoundedUnder_of_eventually_ge (a := 0) <|
        Eventually.of_forall fun n => ((C n).distance_mem_unitInterval _).1)
    filter_upwards [shifts c, he] with n hn hd
    exact hd.trans_le ((C n).distance_antitone (Nat.floor_mono hn.1))

/-- **Peres product condition.** The finite irreducible aperiodic chains must be reversible
with respect to their stationary laws and have positive absolute spectral gaps $γ_n$. Require
$γ_n t_{\mathrm{mix}}^{(n)} \to +\infty$, where the mixing time is the first time all starting
states have total variation distance at most $1/4$ from stationarity. We use the discrete-time
gap defining relaxation time: one minus the supremum of the absolute Rayleigh quotients on
nonzero mean-zero functions (gap one on a singleton).

Source: ATLAS, *Cutoff window and the product condition* (Peres product condition). -/
def PeresProductCondition (C : ∀ n, MixingChain (S n)) : Prop :=
  (∀ n, IsDetailedBalance (C n).π (C n).P) ∧
    (∀ n, 0 < absoluteGap (C n).π (C n).P) ∧
    Tendsto (fun n => absoluteGap (C n).π (C n).P * (C n).mixingTime (1 / 4)) atTop atTop

/-- For finite irreducible aperiodic reversible chains with positive absolute gaps, the Peres
product condition holds exactly when the relaxation times (reciprocals of the absolute gaps)
are little-o of the worst-case $1/4$ mixing times. Equivalence derived here. -/
theorem peresProductCondition_iff_isLittleO (C : ∀ n, MixingChain (S n))
    (hrev : ∀ n, IsDetailedBalance (C n).π (C n).P)
    (hgap : ∀ n, 0 < absoluteGap (C n).π (C n).P) :
    PeresProductCondition C ↔
      (fun n => (relaxationTime (C n).π (C n).P).toReal) =o[atTop]
        (fun n => ((C n).mixingTime (1 / 4) : ℝ)) := by
  rw [PeresProductCondition, and_iff_right hrev, and_iff_right hgap]
  let g := fun n => absoluteGap (C n).π (C n).P
  let m := fun n => ((C n).mixingTime (1 / 4) : ℝ)
  have hg (n : ℕ) : g n ≠ 0 := (hgap n).ne'
  have hr (n : ℕ) : g n * (relaxationTime (C n).π (C n).P).toReal = 1 := by
    rw [relaxationTime_eq_inv, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hgap n).le]
    exact mul_inv_cancel₀ (hg n)
  have hm (n : ℕ) : g n * m n / g n = m n := mul_div_cancel_left₀ _ (hg n)
  have hn (n : ℕ) : ‖g n * m n‖ = g n * m n :=
    Real.norm_of_nonneg (mul_nonneg (hgap n).le (Nat.cast_nonneg _))
  have h := isLittleO_mul_iff_isLittleO_div (l := atTop) (f := g)
    (g := fun n => (relaxationTime (C n).π (C n).P).toReal) (h := fun n => g n * m n)
    (Eventually.of_forall hg)
  simp only [hr, hm, isLittleO_const_left_of_ne one_ne_zero, hn] at h
  exact h

end MathlibExt.Probability.MarkovMixing
