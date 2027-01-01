/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.LyapunovReturn
public import MathlibExt.Probability.MarkovChain.SmallSets
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.InformationTheory.DobrushinContraction

/-!
# Geometric ergodicity in total variation

A Markov kernel $P$ with a stationary probability measure $\pi$ is geometrically ergodic when, from
$\pi$-almost every starting state $x$, its $n$-step laws $P^n(x, \cdot)$ approach $\pi$ in total
variation at one geometric rate, with a prefactor that may depend on $x$ and is finite
$\pi$-almost everywhere. Which kernels are geometrically ergodic, and does the definition ask what
it should?

* `IsGeometricallyErgodic`: for a Markov kernel $P$ on a measurable space and a probability measure
  $\pi$, the measure $\pi$ is stationary and there are $0 < \rho < 1$ and a measurable
  $M : X \to [0, \infty]$, finite $\pi$-almost everywhere, with
  $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le M(x) \rho^n$ for every $n \ge 1$ and $\pi$-almost every
  $x$.
* `isGeometricallyErgodic_iff_ae_forall`: for a Markov kernel and a probability measure, the bounds
  may equivalently be asked for all $n \ge 1$ at once on one set of full $\pi$-measure.
* `isGeometricallyErgodic_of_doeblin`: for a Markov kernel $P$ with
  $P^m(x, A) \ge \varepsilon \nu(A)$ for all $x$ and measurable $A$, where $m \ge 1$,
  $\varepsilon > 0$ and $\nu$ is a probability measure, and a stationary probability measure $\pi$:
  $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le (1 - \varepsilon)^{\lfloor n/m \rfloor}$ and
  $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le 2 ((1 - \varepsilon/2)^{1/m})^n$ for every $x$ and $n$,
  and $P$ is geometrically ergodic with respect to $\pi$, with the constant prefactor $2$.
* `isGeometricallyErgodic_id_iff`: on a measurable space with measurable singletons, the identity
  kernel is geometrically ergodic with respect to a probability measure $\pi$ if and only if $\pi$
  is a point mass.

**Reading.** The rate of a geometrically ergodic kernel is common to $\pi$-almost all starting
states, while the prefactor may depend on the start; nothing is asked from the starting states of a
set of $\pi$-measure $0$. For a Markov kernel with a minorization of some $m$-step kernel on the
whole space and a stationary probability measure, the bounds hold from every starting state, with a
constant prefactor. On a space with measurable singletons the identity kernel keeps every
probability measure stationary but is geometrically ergodic only with respect to point masses, so
stationarity alone does not give geometric ergodicity.

## References

* G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*,
  Probability Surveys 1 (2004).
* R. L. Dobrushin, *Central limit theorem for nonstationary Markov chains. I*, Theory of Probability
  and its Applications 1 (1956).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open MathlibExt.Probability.TotalVariationDistance

namespace ProbabilityTheory.Kernel

variable {α : Type*} [MeasurableSpace α]

/-- **Geometric ergodicity in total variation.** Let $P$ be a Markov kernel on a measurable space
$X$, with $n$-step kernels $P^n$, and let $\pi$ be a probability measure on $X$. Write
$\|\mu - \nu\|_{\mathrm{TV}} = \sup_A |\mu(A) - \nu(A)|$ over measurable sets $A$. The kernel is
geometrically ergodic with respect to $\pi$ when $\pi$ is stationary for $P$, which means
$\int P(x, \cdot)\, \pi(dx) = \pi$, and there are a number $0 < \rho < 1$ and a measurable function
$M : X \to [0, \infty]$, finite $\pi$-almost everywhere, such that
$\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le M(x) \rho^n$ for every integer $n \ge 1$ and $\pi$-almost
every $x$.

Source: the definition of G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and
MCMC algorithms*, Probability Surveys 1 (2004). -/
def IsGeometricallyErgodic (κ : Kernel α α) [IsMarkovKernel κ] (π : Measure α)
    [IsProbabilityMeasure π] : Prop :=
  κ.Invariant π ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ M : α → ℝ≥0∞, Measurable M ∧
    (∀ᵐ x ∂π, M x ≠ ∞) ∧ ∀ n : ℕ, 1 ≤ n → ∀ᵐ x ∂π,
      ENNReal.ofReal (totalVariationDist ((κ ^ n) x) π) ≤ M x * ENNReal.ofReal (ρ ^ n)

/-- **For a Markov kernel and a probability measure, the bounds of geometric ergodicity may be asked
for all times at once on one set of full measure.** Let $P$ be a Markov kernel on a measurable space
$X$ and $\pi$ a probability measure on $X$, and write
$\|\mu - \nu\|_{\mathrm{TV}} = \sup_A |\mu(A) - \nu(A)|$ over measurable sets $A$. Then $P$ is
geometrically ergodic with respect to $\pi$ if and only if $\pi$ is stationary for $P$ and there are
$0 < \rho < 1$ and a measurable $M : X \to [0, \infty]$ such that, for $\pi$-almost every $x$,
$M(x) < \infty$ and $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le M(x) \rho^n$ for every $n \ge 1$.

Source: derived here. -/
theorem isGeometricallyErgodic_iff_ae_forall (κ : Kernel α α) [IsMarkovKernel κ]
    (π : Measure α) [IsProbabilityMeasure π] :
    IsGeometricallyErgodic κ π ↔ κ.Invariant π ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ M : α → ℝ≥0∞,
      Measurable M ∧ ∀ᵐ x ∂π, M x ≠ ∞ ∧ ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (totalVariationDist ((κ ^ n) x) π) ≤ M x * ENNReal.ofReal (ρ ^ n) := by
  constructor
  · rintro ⟨hinv, ρ, h0, h1, M, hM, hfin, hb⟩
    refine ⟨hinv, ρ, h0, h1, M, hM, ?_⟩
    have hall : ∀ᵐ x ∂π, ∀ n : ℕ, 1 ≤ n →
        ENNReal.ofReal (totalVariationDist ((κ ^ n) x) π) ≤ M x * ENNReal.ofReal (ρ ^ n) := by
      rw [ae_all_iff]
      intro n
      by_cases hn : 1 ≤ n
      · filter_upwards [hb n hn] with x hx using fun _ => hx
      · exact ae_of_all _ fun x h => absurd h hn
    filter_upwards [hfin, hall] with x hx hy using ⟨hx, hy⟩
  · rintro ⟨hinv, ρ, h0, h1, M, hM, h⟩
    refine ⟨hinv, ρ, h0, h1, M, hM, ?_, fun n hn => ?_⟩
    · filter_upwards [h] with x hx using hx.1
    · filter_upwards [h] with x hx using hx.2 n hn

-- The powers of a kernel leave its invariant measures invariant.
private theorem invariant_pow {κ : Kernel α α} {π : Measure α} (hπ : κ.Invariant π) (n : ℕ) :
    (κ ^ n).Invariant π := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Measure.id_comp
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp hπ

-- Under a minorization of the `m`-step kernel on the whole space, two rows of the `m`-step kernel
-- are within `1 - ε` in total variation.
private theorem totalVariationDist_pow_le_one_sub {κ : Kernel α α} [IsMarkovKernel κ] {m : ℕ}
    {ε : ℝ≥0} {ν : Measure α} [IsProbabilityMeasure ν] (hd : IsSmallSetWith κ Set.univ m ε ν)
    (x x' : α) :
    totalVariationDist ((κ ^ m) x) ((κ ^ m) x') ≤ 1 - ε := by
  have minor (y : α) {A : Set α} (hA : MeasurableSet A) :
      (ε : ℝ) * ν.real A ≤ ((κ ^ m) y).real A := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (measure_ne_top _ _) (hd y (Set.mem_univ y) A hA)
  refine ciSup_le fun ⟨A, hA⟩ => ?_
  have bound (y z : α) : ((κ ^ m) y).real A - ((κ ^ m) z).real A ≤ 1 - ε := by
    have h := minor y hA.compl
    rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at h
    linarith [minor z hA]
  exact abs_sub_le_iff.mpr ⟨bound x x', bound x' x⟩

-- The total variation distance to an invariant measure contracts by `1 - ε` over `m` steps.
private theorem totalVariationDist_pow_mul_le {κ : Kernel α α} [IsMarkovKernel κ] {m : ℕ}
    {ε : ℝ≥0} {ν : Measure α} [IsProbabilityMeasure ν] (hd : IsSmallSetWith κ Set.univ m ε ν)
    {π : Measure α} [IsProbabilityMeasure π] (hπ : κ.Invariant π) (μ : Measure α)
    [IsProbabilityMeasure μ] (q : ℕ) :
    totalVariationDist ((κ ^ (m * q)) ∘ₘ μ) π ≤ (1 - ε) ^ q * totalVariationDist μ π := by
  have hε1 : (ε : ℝ) ≤ 1 := by
    obtain ⟨x⟩ : Nonempty α := nonempty_of_isProbabilityMeasure π
    exact_mod_cast hd.le_one (Set.mem_univ x)
  have hη : MathlibExt.InformationTheory.DobrushinContraction.dobrushinCoeff (κ ^ m) ≤ 1 - ε :=
    Real.iSup_le (fun x => Real.iSup_le (fun x' => totalVariationDist_pow_le_one_sub hd x x')
      (by linarith)) (by linarith)
  induction q with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, show (1 : Kernel α α) = Kernel.id from rfl,
      Measure.id_comp, le_refl]
  | succ q ih =>
    have hpow : κ ^ (m * (q + 1)) = (κ ^ m) ∘ₖ (κ ^ (m * q)) := by
      rw [mul_add, mul_one, add_comm, Kernel.pow_add]
    have hπ' : (κ ^ m : Kernel α α) ∘ₘ π = π := (invariant_pow hπ m).def
    have hc := MathlibExt.InformationTheory.DobrushinContraction.totalVariationDist_comp_le
      (κ ^ m) ((κ ^ (m * q) : Kernel α α) ∘ₘ μ) π
    rw [pow_succ', mul_assoc]
    simpa only [hπ', Measure.comp_assoc, ← hpow] using
      hc.trans (mul_le_mul hη ih totalVariationDist_nonneg (by linarith))

-- With `0 < ε ≤ 1` and `m ≥ 1`, the bound after the whole blocks of `m` steps is at most twice
-- a geometric bound with ratio `(1 - ε / 2) ^ (1 / m)`.
private theorem one_sub_pow_div_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) : (1 - ε) ^ (n / m) ≤ 2 * ((1 - ε / 2) ^ ((1 : ℝ) / m)) ^ n := by
  set b := 1 - ε / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  have hb1 : b ≤ 1 := by rw [hb]; linarith
  have hbh : 1 / 2 ≤ b := by rw [hb]; linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 - ε) ^ (n / m) ≤ b ^ (n / m) :=
    pow_le_pow_left₀ (by linarith) (by rw [hb]; linarith) _
  have h2 : ((n : ℝ) / m) - 1 ≤ ((n / m : ℕ) : ℝ) := by
    have hlt : n < m * (n / m + 1) := by
      have := Nat.div_add_mod n m
      have := Nat.mod_lt n (show 0 < m by omega)
      nlinarith
    have hlt' : (n : ℝ) < m * ((n / m : ℕ) + 1 : ℝ) := by exact_mod_cast hlt
    rw [div_sub_one hmR.ne', div_le_iff₀ hmR]
    nlinarith
  have h3 : b ^ (n / m) ≤ b ^ (((n : ℝ) / m) - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1 h2
  have h4 : b ^ (((n : ℝ) / m) - 1) = b ^ ((n : ℝ) / m) / b := by
    rw [Real.rpow_sub hb0, Real.rpow_one]
  have h5 : (b ^ ((1 : ℝ) / m)) ^ n = b ^ ((n : ℝ) / m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
    congr 1
    field_simp
  rw [h5]
  calc (1 - ε) ^ (n / m) ≤ b ^ ((n : ℝ) / m) / b := h1.trans (h3.trans h4.le)
    _ ≤ 2 * b ^ ((n : ℝ) / m) := by
      rw [div_le_iff₀ hb0]
      have := Real.rpow_nonneg hb0.le ((n : ℝ) / m)
      nlinarith

/-- **A Markov kernel with a minorization of an $m$-step kernel on the whole space and a stationary
probability measure is geometrically ergodic with a constant prefactor.** Let $P$ be a Markov kernel
on a measurable space $X$, let $m \ge 1$, $\varepsilon > 0$ and $\nu$ a probability measure with
$P^m(x, A) \ge \varepsilon \nu(A)$ for every $x \in X$ and every measurable set $A$, and let $\pi$
be a probability measure stationary for $P$. Write
$\|\mu - \nu\|_{\mathrm{TV}} = \sup_A |\mu(A) - \nu(A)|$ over measurable sets $A$. Then:

1. $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le (1 - \varepsilon)^{\lfloor n/m \rfloor}$ for every $x$
   and every $n \ge 0$;
2. $\|P^n(x, \cdot) - \pi\|_{\mathrm{TV}} \le 2 \rho^n$ for every $x$ and every $n \ge 0$, with
   $\rho = (1 - \varepsilon/2)^{1/m}$;
3. $P$ is geometrically ergodic with respect to $\pi$.

Source: in substance, items 1 and 3 are in G. O. Roberts and J. S. Rosenthal, *General state space
Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), where the bound of item 1 makes
the chain uniformly ergodic, that is geometrically ergodic with a constant prefactor; the proof here
uses the contraction of total variation of R. L. Dobrushin, *Central limit theorem for nonstationary
Markov chains. I*, Theory of Probability and its Applications 1 (1956). Derived here: item 2, with
its explicit constants, and the proofs. -/
theorem isGeometricallyErgodic_of_doeblin {κ : Kernel α α} [IsMarkovKernel κ] {m : ℕ}
    (hm : 1 ≤ m) {ε : ℝ≥0} (hε : 0 < ε) {ν : Measure α} [IsProbabilityMeasure ν]
    (hd : IsSmallSetWith κ Set.univ m ε ν) {π : Measure α} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    (∀ (n : ℕ) (x : α),
      totalVariationDist ((κ ^ n) x) π ≤ (1 - (ε : ℝ)) ^ (n / m)) ∧
    (∀ (n : ℕ) (x : α),
      totalVariationDist ((κ ^ n) x) π ≤ 2 * ((1 - (ε : ℝ) / 2) ^ ((1 : ℝ) / m)) ^ n) ∧
    IsGeometricallyErgodic κ π := by
  have hε1 : (ε : ℝ) ≤ 1 := by
    obtain ⟨x⟩ : Nonempty α := nonempty_of_isProbabilityMeasure π
    exact_mod_cast hd.le_one (Set.mem_univ x)
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hblock : ∀ (n : ℕ) (x : α),
      totalVariationDist ((κ ^ n) x) π ≤ (1 - (ε : ℝ)) ^ (n / m) := by
    intro n x
    have hsplit : (κ ^ n) x = (κ ^ (m * (n / m)) : Kernel α α) ∘ₘ ((κ ^ (n % m)) x) := by
      conv_lhs => rw [← Nat.div_add_mod n m, Kernel.pow_add, Kernel.comp_apply]
    simpa only [← hsplit, mul_one] using (totalVariationDist_pow_mul_le hd hπ
      ((κ ^ (n % m)) x) (n / m)).trans
        (mul_le_mul_of_nonneg_left totalVariationDist_le_one (pow_nonneg (by linarith) _))
  have hgeo : ∀ (n : ℕ) (x : α),
      totalVariationDist ((κ ^ n) x) π ≤ 2 * ((1 - (ε : ℝ) / 2) ^ ((1 : ℝ) / m)) ^ n :=
    fun n x => (hblock n x).trans (one_sub_pow_div_le hε0 hε1 hm n)
  refine ⟨hblock, hgeo, hπ, (1 - (ε : ℝ) / 2) ^ ((1 : ℝ) / m), ?_, ?_, fun _ => 2, measurable_const,
    ae_of_all _ fun _ => ENNReal.ofNat_ne_top, fun n _ => ae_of_all _ fun x => ?_⟩
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  · have h := ENNReal.ofReal_le_ofReal (hgeo n x)
    rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h

/-- **On a space with measurable singletons, the identity kernel is geometrically ergodic with
respect to a probability measure exactly when that measure is a point mass.** Let $X$ be a
measurable space in which every singleton is measurable and $\pi$ a probability measure on $X$. The
identity kernel, with $P(x, \cdot)$ the point mass at $x$, is geometrically ergodic with respect to
$\pi$ if and only if $\pi$ is the point mass at some point $a \in X$.

Source: derived here. -/
theorem isGeometricallyErgodic_id_iff [MeasurableSingletonClass α] (π : Measure α)
    [IsProbabilityMeasure π] :
    IsGeometricallyErgodic (Kernel.id : Kernel α α) π ↔ ∃ a, π = Measure.dirac a := by
  have hpow : ∀ n : ℕ, ∀ x : α, ((Kernel.id : Kernel α α) ^ n) x = Measure.dirac x := by
    intro n x
    rw [show (Kernel.id : Kernel α α) ^ n = 1 from one_pow n]
    exact Kernel.id_apply x
  constructor
  · intro h
    obtain ⟨-, ρ, h0, h1, M, -, hae⟩ := (isGeometricallyErgodic_iff_ae_forall _ π).mp h
    obtain ⟨x, hxM, hx⟩ := hae.exists
    refine ⟨x, ?_⟩
    have hlim : Tendsto (fun n : ℕ => M x * ENNReal.ofReal (ρ ^ n)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (ρ ^ n)) atTop (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1)
        rw [ENNReal.ofReal_zero] at this
        exact this
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hxM)
    have hle : ENNReal.ofReal (totalVariationDist (Measure.dirac x) π) ≤ 0 := by
      refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      have := hx n hn
      simpa only [hpow] using this
    have h0' : totalVariationDist (Measure.dirac x) π = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)) totalVariationDist_nonneg
    exact ((totalVariationDist_eq_zero_iff).mp h0').symm
  · rintro ⟨a, rfl⟩
    refine ⟨Measure.id_comp, 1 / 2, by norm_num, by norm_num, fun _ => 0, measurable_const,
      ae_of_all _ fun _ => ENNReal.zero_ne_top, fun n _ => ?_⟩
    filter_upwards [(ae_dirac_iff (measurableSet_singleton a)).mpr rfl] with x hx
    subst hx
    simp only [hpow, totalVariationDist_self, ENNReal.ofReal_zero, zero_le]

end ProbabilityTheory.Kernel
