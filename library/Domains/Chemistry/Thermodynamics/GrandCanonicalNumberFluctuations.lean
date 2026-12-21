/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Particle-number fluctuations in the grand canonical ensemble

For canonical partition functions `Q N ≥ 0` with `Q 0 = 1` and some `Q N > 0` with `N ≥ 1`,
the grand partition function `Ξ μ = ∑ N, exp (μ N / (k T)) Q N` is assumed finite on an open
set of chemical potentials. On that set the grand-canonical pressure has derivative the mean
density, the particle-number variance is `k T` times the derivative of the mean number, and
the variance equals `⟨N⟩ n k T κ_T` for the isothermal compressibility of this equation of
state. The classical ideal gas gives the Poisson law. The series form is a private helper; the
theorem `WantedExt.Chemistry.particleNumberFluctuations` restates it with the particle number's
law as a sum of Dirac measures, its variance as `ProbabilityTheory.variance` and the ideal-gas
law as `poissonMeasure`.

## References

* [M. Kardar, *Statistical Mechanics I: Statistical Mechanics of Particles* (MIT
  OpenCourseWare 8.333, Fall 2013, Lecture 17, Section V.D, eqs. (V.52)–(V.54),
  p. 108)][kardar2013statmech]
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations

open Filter Topology
open scoped ContDiff

noncomputable section

/-- Moments of the grand-canonical weights converge wherever the weights do, strictly inside. -/
private lemma summable_moment {s : ℝ} (hs : 0 < s) {Q : ℕ → ℝ} (hQ : ∀ N, 0 ≤ Q N)
    {μ μ' : ℝ} (hμμ' : μ < μ') (hsum : Summable fun N : ℕ => Real.exp (μ' * N / s) * Q N)
    (j : ℕ) : Summable fun N : ℕ => (N : ℝ) ^ j * (Real.exp (μ * N / s) * Q N) := by
  set δ := (μ' - μ) / s with hδ
  have hδpos : 0 < δ := div_pos (by linarith) hs
  have hr : ‖Real.exp (-δ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa using Real.exp_lt_exp.2 (show -δ < 0 by linarith)
  have hlim := (summable_pow_mul_geometric_of_norm_lt_one j hr).tendsto_atTop_zero
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ j * Real.exp (-δ) ^ N ≤ 1 :=
    hlim.eventually (ge_mem_nhds one_pos)
  refine hsum.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with N hN
  have hsplit : Real.exp (μ * N / s) = Real.exp (-δ) ^ N * Real.exp (μ' * N / s) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hδ]
    congr 1
    field_simp
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := hQ N; positivity), hsplit]
  calc (N : ℝ) ^ j * (Real.exp (-δ) ^ N * Real.exp (μ' * N / s) * Q N)
      = ((N : ℝ) ^ j * Real.exp (-δ) ^ N) * (Real.exp (μ' * N / s) * Q N) := by ring
    _ ≤ 1 * (Real.exp (μ' * N / s) * Q N) := by
        gcongr
        have := hQ N
        positivity
    _ = Real.exp (μ' * N / s) * Q N := one_mul _

/-- Termwise differentiation of a grand-canonical moment. -/
private lemma hasDerivAt_moment {s : ℝ} (hs : 0 < s) {Q : ℕ → ℝ} (hQ : ∀ N, 0 ≤ Q N)
    {I : Set ℝ} (hI : IsOpen I)
    (hsum : ∀ μ ∈ I, Summable fun N : ℕ => Real.exp (μ * N / s) * Q N) {μ : ℝ} (hμ : μ ∈ I)
    (j : ℕ) :
    HasDerivAt (fun ν => ∑' N : ℕ, (N : ℝ) ^ j * (Real.exp (ν * N / s) * Q N))
      (1 / s * ∑' N : ℕ, (N : ℝ) ^ (j + 1) * (Real.exp (μ * N / s) * Q N)) μ := by
  obtain ⟨μ', hμμ', hμ'I⟩ := Filter.Eventually.exists_gt (hI.mem_nhds hμ)
  obtain ⟨μ'', hμ'μ'', hμ''I⟩ := Filter.Eventually.exists_gt (hI.mem_nhds hμ'I)
  have hu := (summable_moment hs hQ hμ'μ'' (hsum μ'' hμ''I) (j + 1)).mul_left (1 / s)
  have hderiv : ∀ (N : ℕ) (y : ℝ), y ∈ Set.Iio μ' →
      HasDerivAt (fun ν => (N : ℝ) ^ j * (Real.exp (ν * N / s) * Q N))
        ((N : ℝ) ^ j * (Real.exp (y * N / s) * (1 * N / s) * Q N)) y := by
    intro N y _
    exact ((((hasDerivAt_id y).mul_const (N : ℝ)).div_const s).exp.mul_const (Q N)).const_mul _
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Iio isPreconnected_Iio hderiv
    (fun N y hy => by
      have hQN := hQ N
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : Real.exp (y * N / s) ≤ Real.exp (μ' * N / s) := by
        apply Real.exp_le_exp.2
        have hy' : y ≤ μ' := le_of_lt hy
        gcongr
      calc (N : ℝ) ^ j * (Real.exp (y * N / s) * (1 * N / s) * Q N)
          = 1 / s * ((N : ℝ) ^ (j + 1) * (Real.exp (y * N / s) * Q N)) := by ring
        _ ≤ 1 / s * ((N : ℝ) ^ (j + 1) * (Real.exp (μ' * N / s) * Q N)) := by gcongr)
    hμμ' (summable_moment hs hQ hμμ' (hsum μ' hμ'I) j) hμμ'
  convert h using 1
  rw [← tsum_mul_left]
  congr 1
  ext N
  ring

/-- Every grand-canonical moment is smooth on the open set of convergence. -/
private lemma contDiffOn_moment {s : ℝ} (hs : 0 < s) {Q : ℕ → ℝ} (hQ : ∀ N, 0 ≤ Q N)
    {I : Set ℝ} (hI : IsOpen I)
    (hsum : ∀ μ ∈ I, Summable fun N : ℕ => Real.exp (μ * N / s) * Q N) (m : ℕ) :
    ∀ j : ℕ, ContDiffOn ℝ m
      (fun ν => ∑' N : ℕ, (N : ℝ) ^ j * (Real.exp (ν * N / s) * Q N)) I := by
  induction m with
  | zero =>
    intro j
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun μ hμ => (hasDerivAt_moment hs hQ hI hsum hμ j).continuousAt.continuousWithinAt
  | succ m ih =>
    intro j
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun μ hμ => (hasDerivAt_moment hs hQ hI hsum hμ j).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_const.mul (ih (j + 1))).congr fun μ hμ =>
      (hasDerivAt_moment hs hQ hI hsum hμ j).deriv

/-- Series form of `WantedExt.Chemistry.particleNumberFluctuations`. Let `k, T, V > 0` and let
`Q N ≥ 0` (`N = 0, 1, 2, …`) be canonical partition functions at fixed `V` and `T` with
`Q 0 = 1` and `Q N > 0` for some `N ≥ 1`. Let `I` be an open set of chemical potentials (for
instance a nonempty open interval) on which the grand partition function
`Ξ μ = ∑' N, exp (μ N / (k T)) Q N` converges. Write `P μ N = exp (μ N / (k T)) Q N / Ξ μ`,
`mean μ = ∑' N, N P μ N`, `var μ = ∑' N, N ^ 2 P μ N - (mean μ) ^ 2`, the grand-canonical
pressure `p μ = (k T / V) log (Ξ μ)`, the density `n μ = mean μ / V` and the isothermal
compressibility of this equation of state `κ μ = (1 / n μ) ((dn/dμ) / (dp/dμ))`. Then `Ξ` is
smooth on `I`, and at every `μ ∈ I`:

1. `p` has derivative `n μ`, and `mean μ = V dp/dμ`;
2. `mean` has derivative `var μ / (k T)`, and `var μ = k T d(mean)/dμ`;
3. `κ μ = (dn/dμ) / (n μ) ^ 2`, `var μ = mean μ · n μ · k T · κ μ` and
   `var μ / (mean μ) ^ 2 = k T κ μ / V`;
4. `Ξ μ > 0`; `P μ` is a probability law on `ℕ` (nonnegative, summing to `1`) with a finite
   second moment; `mean` and `n` are differentiable at `μ`; and `n μ`, `var μ` and `κ μ` are
   positive;
5. if `Q N = q ^ N / N!` for every `N`, with `q > 0` (the classical ideal gas), then `P μ` is the
   Poisson law `P μ N = exp (-λ) λ ^ N / N!` with mean `mean μ = λ = q exp (μ / (k T))`, and
   `var μ = mean μ` and `κ μ = 1 / (n μ k T)`.

Sources: [M. Kardar, *Statistical Mechanics I: Statistical Mechanics of Particles* (MIT
OpenCourseWare 8.333, Fall 2013, Lecture 17, Section V.D, eqs. (V.52)–(V.54),
p. 108)][kardar2013statmech], for items 1 and 2 and the identity of item 3 relating the variance
over the mean to n k T κ, where the source's κ is -(1/V) ∂V/∂P at fixed N and T; this
declaration's κ is the compressibility of the grand-canonical equation of state (this
declaration's convention).
[D. Tong, *Statistical Physics* (Section 5.1.3, Fluctuations)][tongstatphys] (not read;
unverified), for the same identity. Item 4, the second form of item 3 and the ideal-gas case of
item 5 are derived here. Background on critical opalescence: [P. N. Sen, *Fluctuations Near
Equilibrium* (Chapter 3, introduction and §3.11)][senfluctuations]; [A. Einstein, *Theorie der
Opaleszenz von homogenen Flüssigkeiten und Flüssigkeitsgemischen in der Nähe des kritischen
Zustandes* (Annalen der Physik 338 (1910), 1275–1298)][einstein1910opaleszenz] (not read;
unverified). -/
private theorem grandCanonical_numberVariance_eq_compressibility {k T V : ℝ} (hk : 0 < k)
    (hT : 0 < T) (hV : 0 < V) (Q : ℕ → ℝ) (hQ0 : Q 0 = 1) (hQ : ∀ N, 0 ≤ Q N)
    (hQpos : ∃ N, 1 ≤ N ∧ 0 < Q N) {I : Set ℝ} (hI : IsOpen I)
    (hsum : ∀ μ ∈ I, Summable fun N : ℕ => Real.exp (μ * N / (k * T)) * Q N)
    (Ξ : ℝ → ℝ) (hΞ : ∀ μ, Ξ μ = ∑' N : ℕ, Real.exp (μ * N / (k * T)) * Q N)
    (P : ℝ → ℕ → ℝ) (hP : ∀ μ N, P μ N = Real.exp (μ * N / (k * T)) * Q N / Ξ μ)
    (mean : ℝ → ℝ) (hmean : ∀ μ, mean μ = ∑' N : ℕ, (N : ℝ) * P μ N)
    (var : ℝ → ℝ) (hvar : ∀ μ, var μ = ∑' N : ℕ, (N : ℝ) ^ 2 * P μ N - mean μ ^ 2)
    (p n κ : ℝ → ℝ) (hp : ∀ μ, p μ = k * T / V * Real.log (Ξ μ))
    (hn : ∀ μ, n μ = mean μ / V) (hκ : ∀ μ, κ μ = 1 / n μ * (deriv n μ / deriv p μ)) :
    ContDiffOn ℝ ∞ Ξ I ∧ ∀ μ ∈ I,
      (HasDerivAt p (n μ) μ ∧ mean μ = V * deriv p μ) ∧
      (HasDerivAt mean (var μ / (k * T)) μ ∧ var μ = k * T * deriv mean μ) ∧
      (κ μ = deriv n μ / n μ ^ 2 ∧ var μ = mean μ * n μ * (k * T) * κ μ ∧
        var μ / mean μ ^ 2 = k * T * κ μ / V) ∧
      (0 < Ξ μ ∧ (∀ N, 0 ≤ P μ N) ∧ HasSum (P μ) 1 ∧
        Summable (fun N : ℕ => (N : ℝ) ^ 2 * P μ N) ∧ DifferentiableAt ℝ mean μ ∧
        DifferentiableAt ℝ n μ ∧ 0 < n μ ∧ 0 < var μ ∧ 0 < κ μ) ∧
      (∀ q : ℝ, 0 < q → (∀ N, Q N = q ^ N / N.factorial) →
        (∀ N, P μ N = Real.exp (-(q * Real.exp (μ / (k * T)))) *
          (q * Real.exp (μ / (k * T))) ^ N / N.factorial) ∧
        mean μ = q * Real.exp (μ / (k * T)) ∧ var μ = mean μ ∧
        κ μ = 1 / (n μ * (k * T))) := by
  set s := k * T with hs_def
  have hs : 0 < s := mul_pos hk hT
  -- The moments `S j ν = ∑' N, N ^ j exp (ν N / s) Q N`.
  set S : ℕ → ℝ → ℝ := fun j ν => ∑' N : ℕ, (N : ℝ) ^ j * (Real.exp (ν * N / s) * Q N)
    with hS_def
  have hΞS : Ξ = S 0 := funext fun ν => by simp [hS_def, hΞ]
  have hderS : ∀ μ ∈ I, ∀ j, HasDerivAt (S j) (1 / s * S (j + 1) μ) μ :=
    fun μ hμ j => hasDerivAt_moment hs hQ hI hsum hμ j
  have hsumS : ∀ μ ∈ I, ∀ j, Summable fun N : ℕ => (N : ℝ) ^ j * (Real.exp (μ * N / s) * Q N) :=
    fun μ hμ j => by
      obtain ⟨μ', hμμ', hμ'I⟩ := Filter.Eventually.exists_gt (hI.mem_nhds hμ)
      exact summable_moment hs hQ hμμ' (hsum μ' hμ'I) j
  -- Mean and second moment as quotients of moments, everywhere.
  have hmeanS : mean = fun ν => S 1 ν / Ξ ν := funext fun ν => by
    rw [hmean, hS_def]
    simp_rw [hP, pow_one, mul_div_assoc']
    exact tsum_div_const
  have hsecS : ∀ ν, ∑' N : ℕ, (N : ℝ) ^ 2 * P ν N = S 2 ν / Ξ ν := fun ν => by
    simp_rw [hP, mul_div_assoc']
    exact tsum_div_const
  have hpfun : p = fun ν => s / V * Real.log (Ξ ν) := funext hp
  have hnfun : n = fun ν => mean ν / V := funext hn
  -- Positivity of the moments.
  have hΞpos : ∀ μ ∈ I, 0 < Ξ μ := fun μ hμ => by
    rw [hΞ]
    have h0 := (hsum μ hμ).le_tsum 0 (fun N _ => by have := hQ N; positivity)
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, hQ0, one_mul] at h0
    linarith
  obtain ⟨N₀, hN₀, hQN₀⟩ := hQpos
  have hS1pos : ∀ μ ∈ I, 0 < S 1 μ := fun μ hμ => by
    have h0 := (hsumS μ hμ 1).le_tsum N₀ (fun N _ => by have := hQ N; positivity)
    have hpos : 0 < (N₀ : ℝ) ^ 1 * (Real.exp (μ * N₀ / s) * Q N₀) := by
      have : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN₀
      have := Real.exp_pos (μ * N₀ / s)
      positivity
    exact lt_of_lt_of_le hpos h0
  -- Derivatives of `Ξ`, `p`, `mean` and `n`.
  have hderΞ : ∀ μ ∈ I, HasDerivAt Ξ (1 / s * S 1 μ) μ := fun μ hμ => hΞS ▸ hderS μ hμ 0
  have hvarS : ∀ μ, var μ = S 2 μ / Ξ μ - (S 1 μ / Ξ μ) ^ 2 := fun μ => by
    rw [hvar, hsecS, hmeanS]
  have hderp : ∀ μ ∈ I, HasDerivAt p (n μ) μ := fun μ hμ => by
    have hne := (hΞpos μ hμ).ne'
    rw [hpfun, hn, hmeanS]
    convert ((hderΞ μ hμ).log hne).const_mul (s / V) using 1
    field_simp
  have hdermean : ∀ μ ∈ I, HasDerivAt mean (var μ / s) μ := fun μ hμ => by
    have hne := (hΞpos μ hμ).ne'
    rw [hvarS, hmeanS]
    convert (hderS μ hμ 1).div (hderΞ μ hμ) hne using 1
    field_simp
  have hdern : ∀ μ ∈ I, HasDerivAt n (var μ / s / V) μ := fun μ hμ => by
    rw [hnfun]
    exact (hdermean μ hμ).div_const V
  -- Positivity of the variance.
  have hvarpos : ∀ μ ∈ I, 0 < var μ := fun μ hμ => by
    have hne := (hΞpos μ hμ).ne'
    set m := S 1 μ / Ξ μ with hm
    have hmpos : 0 < m := div_pos (hS1pos μ hμ) (hΞpos μ hμ)
    set f : ℕ → ℝ := fun N : ℕ => ((N : ℝ) - m) ^ 2 * (Real.exp (μ * N / s) * Q N) with hf
    have h0 := hsumS μ hμ 0
    have h1 := hsumS μ hμ 1
    have h2 := hsumS μ hμ 2
    have hfeq : f = fun N : ℕ => (N : ℝ) ^ 2 * (Real.exp (μ * N / s) * Q N) -
        2 * m * ((N : ℝ) ^ 1 * (Real.exp (μ * N / s) * Q N)) +
        m ^ 2 * ((N : ℝ) ^ 0 * (Real.exp (μ * N / s) * Q N)) := by
      ext N
      simp only [hf]
      ring
    have hfsum : Summable f := by
      rw [hfeq]
      exact (h2.sub (h1.mul_left _)).add (h0.mul_left _)
    have htsum : ∑' N, f N = S 2 μ - 2 * m * S 1 μ + m ^ 2 * S 0 μ := by
      rw [hfeq, (h2.sub (h1.mul_left _)).tsum_add (h0.mul_left _), h2.tsum_sub (h1.mul_left _),
        tsum_mul_left, tsum_mul_left]
    have hf0 := hfsum.le_tsum 0 (fun N _ => by
      simp only [hf]
      have := hQ N
      positivity)
    have hf00 : f 0 = m ^ 2 := by
      simp only [hf]
      norm_num [hQ0]
    rw [hf00, htsum] at hf0
    have hS0 : S 0 μ = Ξ μ := by rw [hΞS]
    rw [hvarS]
    have key : S 2 μ / Ξ μ - m ^ 2 = (S 2 μ - 2 * m * S 1 μ + m ^ 2 * S 0 μ) / Ξ μ := by
      rw [hS0, hm]
      field_simp
      ring
    rw [key]
    exact div_pos (lt_of_lt_of_le (by positivity) hf0) (hΞpos μ hμ)
  refine ⟨?_, fun μ hμ => ?_⟩
  · -- Smoothness of `Ξ`.
    rw [hΞS]
    exact contDiffOn_infty.2 fun m => contDiffOn_moment hs hQ hI hsum m 0
  have hne := (hΞpos μ hμ).ne'
  have hnpos : 0 < n μ := by
    rw [hn, hmeanS]
    exact div_pos (div_pos (hS1pos μ hμ) (hΞpos μ hμ)) hV
  have hdp : deriv p μ = n μ := (hderp μ hμ).deriv
  have hdn : deriv n μ = var μ / s / V := (hdern μ hμ).deriv
  have hdmean : deriv mean μ = var μ / s := (hdermean μ hμ).deriv
  have hmeanV : mean μ = V * n μ := by rw [hn]; field_simp
  have hκeq : κ μ = deriv n μ / n μ ^ 2 := by
    rw [hκ, hdp]
    field_simp
  have hvp := hvarpos μ hμ
  have hκpos : 0 < κ μ := by
    rw [hκeq, hdn]
    exact div_pos (div_pos (div_pos hvp hs) hV) (pow_pos hnpos 2)
  refine ⟨⟨hderp μ hμ, by rw [hdp, hmeanV]⟩, ⟨hdermean μ hμ, by rw [hdmean]; field_simp⟩,
    ⟨hκeq, ?_, ?_⟩, ⟨hΞpos μ hμ, ?_, ?_, ?_, (hdermean μ hμ).differentiableAt,
      (hdern μ hμ).differentiableAt, hnpos, hvp, hκpos⟩, ?_⟩
  · rw [hκeq, hdn, hmeanV]
    field_simp
  · rw [hκeq, hdn, hmeanV]
    field_simp
  · intro N
    rw [hP]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hQ N)) (hΞpos μ hμ).le
  · have h := (hsum μ hμ).hasSum
    rw [← hΞ] at h
    have h' := h.div_const (Ξ μ)
    rw [div_self hne] at h'
    convert h' using 1
    ext N
    rw [hP]
  · have := (hsumS μ hμ 2).div_const (Ξ μ)
    convert this using 1
    ext N
    rw [hP, mul_div_assoc']
  · -- The classical ideal gas.
    intro q hq hQq
    set lam : ℝ → ℝ := fun ν => q * Real.exp (ν / s) with hlam
    have hΞexp : ∀ ν, Ξ ν = Real.exp (lam ν) := fun ν => by
      rw [hΞ, congrFun (Real.exp_eq_exp_ℝ.trans NormedSpace.exp_eq_tsum_div) (lam ν)]
      congr 1
      ext N
      rw [hQq, hlam, mul_pow, ← Real.exp_nat_mul]
      have : ν * N / s = N * (ν / s) := by ring
      rw [this]
      ring
    have hderlam : ∀ ν, HasDerivAt lam (lam ν / s) ν := fun ν => by
      have h := (((hasDerivAt_id ν).div_const s).exp).const_mul q
      refine h.congr_deriv ?_
      simp only [hlam, id]
      ring
    have hmeanlam : ∀ ν ∈ I, mean ν = lam ν := fun ν hν => by
      have hp' : HasDerivAt p (s / V * (lam ν / s)) ν := by
        have hfun : p = fun x => s / V * lam x := funext fun x => by
          rw [hp, hΞexp, Real.log_exp]
        rw [hfun]
        exact (hderlam ν).const_mul _
      have := (hderp ν hν).unique hp'
      rw [hn] at this
      field_simp at this
      linarith
    have hev : mean =ᶠ[𝓝 μ] lam := eventually_of_mem (hI.mem_nhds hμ) hmeanlam
    have hdmean' : deriv mean μ = lam μ / s := by
      rw [hev.deriv_eq]
      exact (hderlam μ).deriv
    have hvarlam : var μ = lam μ := by
      have h := hdmean
      rw [hdmean'] at h
      field_simp at h
      linarith
    refine ⟨fun N => ?_, hmeanlam μ hμ, by rw [hvarlam, hmeanlam μ hμ], ?_⟩
    · rw [hP, hΞexp, hQq, Real.exp_neg, hlam, mul_pow, ← Real.exp_nat_mul]
      have : μ * N / s = N * (μ / s) := by ring
      rw [this]
      field_simp
    · rw [hκeq, hdn, hvarlam, hn, hmeanlam μ hμ]
      have : 0 < lam μ := by positivity
      field_simp

open MeasureTheory in
/-- The law on `ℕ` with masses `w N`, for nonnegative `w` summing to `1` with a summable second
moment: a probability measure with these singleton masses and a finite second moment, whose
first and second moments are the series `∑' N, N w N` and `∑' N, N ^ 2 w N`. -/
private lemma sum_dirac_moments {w : ℕ → ℝ} (hw : ∀ N, 0 ≤ w N) (h1 : HasSum w 1)
    (h2 : Summable fun N : ℕ => (N : ℝ) ^ 2 * w N) (law : Measure ℕ)
    (hlaw : law = Measure.sum fun N : ℕ => ENNReal.ofReal (w N) • Measure.dirac N) :
    IsProbabilityMeasure law ∧ MemLp (fun N : ℕ => (N : ℝ)) 2 law ∧
      (∀ N : ℕ, law.real {N} = w N) ∧ (∀ f : ℕ → ℝ, ∫ N, f N ∂law = ∑' N : ℕ, f N * w N) := by
  subst hlaw
  have hc : ∀ N : ℕ, ENNReal.ofReal (w N) ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun N : ℕ => (N : ℝ) ^ 2)
      (Measure.sum fun N : ℕ => ENNReal.ofReal (w N) • Measure.dirac N) := by
    refine integrable_sum_dirac hc ?_
    convert h2 using 1
    ext N
    rw [ENNReal.toReal_ofReal (hw N), Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
  refine ⟨h1.isProbabilityMeasure_sum_dirac hw,
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).2 hint2,
    fun N => ?_, fun f => ?_⟩
  · rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hw N)]
  · rw [integral_sum_dirac hc]
    congr 1
    ext N
    rw [ENNReal.toReal_ofReal (hw N), smul_eq_mul, mul_comm]

end

end Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations

namespace WantedExt.Chemistry

open MeasureTheory ProbabilityTheory
open scoped ContDiff
open Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations

/-- **Particle-number fluctuations and isothermal compressibility.** Fix volume `V > 0`,
temperature `T > 0`, and Boltzmann's constant `k > 0`, and write `β = 1 / (k * T)`. The
canonical partition coefficients satisfy `Q 0 = 1`, are nonnegative for positive particle
numbers, and are positive for at least one positive particle number. The grand partition
sum `Ξ(μ) = ∑ₙ exp (β * μ * n) * Q n` converges on a nonempty open interval `I` of chemical
potentials. Nonemptiness and the interval property specify the page's domain; the identities
at a point only need convergence on an open neighborhood of that point.

For `μ ∈ I`, the particle number has mass `exp (β * μ * N) * Q N / Ξ(μ)` at `N` and a finite
second moment. Write `m` for its mean and `varN` for its variance, and set pressure
`p = (k * T / V) * log Ξ` and density `n = m / V`. The derivative is with respect to chemical
potential, holding `k`, `T`, `V`, and `Q` fixed. Then `p' = n`, `m = V * p'`, and
`varN = E[N²] - m² = k * T * m'`. The density is differentiable, and the isothermal
compressibility is `κT = (1 / n) * (n' / p') = (1 / n²) * n'`. In particular,
`varN = m * n * k * T * κT`, or equivalently `varN / m² = k * T * κT / V`.
Moreover, `Ξ` is smooth on `I` and positive at every `μ ∈ I`, the mean is differentiable
at each such `μ`, and `n`, `varN`, and `κT` are strictly positive there.

For the classical ideal-gas coefficients `Q N = q₁ ^ N / N!` with `q₁ > 0`, the law is
Poisson with rate `q₁ * exp (β * μ)`. Then `varN = m` and `κT = 1 / (n * k * T)`.

Sources: M. Kardar, *Statistical Mechanics I: Statistical Mechanics of Particles*, MIT
OpenCourseWare 8.333 (Fall 2013), Lecture 17, §V.D, Eqs. (V.52)–(V.54),
https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/resources/lecture-17/;
D. Tong, *Statistical Physics*, §§2.2.4 and 5.1.3, https://www.damtp.cam.ac.uk/user/tong/statphys.html.
The sources give the fluctuation identities. They do not prove, for the general coefficient
hypotheses here, smoothness and positivity of `Ξ`, moment finiteness, or strict positivity of
`n`, `varN`, and `κT`. Tong §2.2.4 gives the ideal-gas grand partition function and
`varN = m`, but neither source proves the Poisson law or the ideal-gas formula
`κT = 1 / (n * k * T)`. -/
public theorem particleNumberFluctuations (V T k : ℝ) (hV : 0 < V) (hT : 0 < T)
    (hk : 0 < k) (Q : ℕ → ℝ) (hQzero : Q 0 = 1)
    (hQnonneg : ∀ N : ℕ, 0 < N → 0 ≤ Q N) (hQpos : ∃ N : ℕ, 0 < N ∧ 0 < Q N)
    (I : Set ℝ) (hI : IsOpen I) (_hInterval : I.OrdConnected) (_hNonempty : I.Nonempty)
    (hSum : ∀ μ ∈ I, Summable (fun N : ℕ => Real.exp ((1 / (k * T)) * μ * N) * Q N)) :
    let β : ℝ := 1 / (k * T)
    let weight (μ : ℝ) (N : ℕ) := Real.exp (β * μ * N) * Q N
    let Ξ (μ : ℝ) := ∑' N : ℕ, weight μ N
    let law (μ : ℝ) : Measure ℕ :=
      Measure.sum (fun N : ℕ => ENNReal.ofReal (weight μ N / Ξ μ) • Measure.dirac N)
    let count (N : ℕ) : ℝ := N
    let mean (μ : ℝ) := ∫ N, count N ∂law μ
    let varN (μ : ℝ) := ProbabilityTheory.variance count (law μ)
    let p (μ : ℝ) := k * T / V * Real.log (Ξ μ)
    let n (μ : ℝ) := mean μ / V
    let κT (μ : ℝ) := (1 / n μ) * (deriv n μ / deriv p μ)
    ContDiffOn ℝ ∞ Ξ I ∧ ∀ μ ∈ I,
      0 < Ξ μ ∧ IsProbabilityMeasure (law μ) ∧ MemLp count 2 (law μ) ∧
      (∀ N : ℕ, (law μ).real {N} = weight μ N / Ξ μ) ∧
      HasDerivAt p (n μ) μ ∧ mean μ = V * deriv p μ ∧
      DifferentiableAt ℝ mean μ ∧ DifferentiableAt ℝ n μ ∧
      varN μ = (∫ N, (count N) ^ 2 ∂law μ) - (mean μ) ^ 2 ∧
      varN μ = k * T * deriv mean μ ∧
      0 < n μ ∧ 0 < varN μ ∧ 0 < κT μ ∧
      κT μ = (1 / (n μ) ^ 2) * deriv n μ ∧
      varN μ = mean μ * n μ * k * T * κT μ ∧
      varN μ / (mean μ) ^ 2 = k * T * κT μ / V ∧
      ∀ q₁ : ℝ, 0 < q₁ → (∀ N : ℕ, Q N = q₁ ^ N / (N.factorial : ℝ)) →
        law μ = poissonMeasure (q₁ * Real.exp (β * μ)).toNNReal ∧
        varN μ = mean μ ∧ κT μ = 1 / (n μ * k * T) := by
  intro β weight Ξ law count mean varN p n κT
  have hQ : ∀ N, 0 ≤ Q N := fun N => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hQzero]
      exact zero_le_one
    · exact hQnonneg N hN
  have hβ : ∀ x : ℝ, β * x = x / (k * T) := fun x => by
    change 1 / (k * T) * x = x / (k * T)
    ring
  have hweight : ∀ μ (N : ℕ), weight μ N = Real.exp (μ * N / (k * T)) * Q N := fun μ N => by
    change Real.exp (β * μ * N) * Q N = _
    rw [mul_assoc, hβ, mul_div_assoc]
  -- The series form, applied to the weights of the statement.
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℕ → ℝ, P = fun μ N => weight μ N / Ξ μ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℝ, m = fun μ => ∑' N : ℕ, (N : ℝ) * P μ N := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → ℝ, v = fun μ => ∑' N : ℕ, (N : ℝ) ^ 2 * P μ N - m μ ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ f : ℝ → ℝ, f = fun μ => m μ / V := ⟨_, rfl⟩
  obtain ⟨κ', hκ'⟩ : ∃ f : ℝ → ℝ, f = fun μ => 1 / n' μ * (deriv n' μ / deriv p μ) :=
    ⟨_, rfl⟩
  have H := grandCanonical_numberVariance_eq_compressibility hk hT hV Q hQzero hQ
    (hQpos.imp fun _ hN => ⟨hN.1, hN.2⟩) hI
    (fun μ hμ => (hSum μ hμ).congr fun N => hweight μ N) Ξ
    (fun μ => tsum_congr fun N => hweight μ N) P (fun μ N => by simp only [hP, hweight]) m
    (fun μ => by simp only [hm]) v (fun μ => by simp only [hv]) p n' κ' (fun μ => rfl)
    (fun μ => by simp only [hn']) (fun μ => by simp only [hκ'])
  have hlaw : ∀ μ, law μ = Measure.sum fun N : ℕ => ENNReal.ofReal (P μ N) • Measure.dirac N :=
    fun μ => by simp only [hP]; rfl
  have hfacts := fun μ (hμ : μ ∈ I) =>
    have h4 := ((H.2 μ hμ).2.2.2.1)
    sum_dirac_moments h4.2.1 h4.2.2.1 h4.2.2.2.1 (law μ) (hlaw μ)
  have hmeanEq : ∀ μ ∈ I, mean μ = m μ := fun μ hμ => by
    change ∫ N, (N : ℝ) ∂law μ = m μ
    rw [(hfacts μ hμ).2.2.2, hm]
  refine ⟨H.1, fun μ hμ => ?_⟩
  obtain ⟨⟨hp1, hp2⟩, ⟨-, hm2⟩, ⟨hk1, hk2, hk3⟩,
    ⟨hΞpos, -, -, -, hdm, hdn, hnpos, hvpos, hκpos⟩, hgas⟩ := H.2 μ hμ
  obtain ⟨hprob, hmem, hreal, hint⟩ := hfacts μ hμ
  have hmeanEv : mean =ᶠ[nhds μ] m := Filter.eventually_of_mem (hI.mem_nhds hμ) hmeanEq
  have hnEv : n =ᶠ[nhds μ] n' := hmeanEv.mono fun ν hν => by
    change mean ν / V = n' ν
    rw [hν, hn']
  have hmeanμ : mean μ = m μ := hmeanEq μ hμ
  have hnμ : n μ = n' μ := hnEv.eq_of_nhds
  have hdmean : deriv mean μ = deriv m μ := hmeanEv.deriv_eq
  have hdnμ : deriv n μ = deriv n' μ := hnEv.deriv_eq
  have hκμ : κT μ = κ' μ := by
    change 1 / n μ * (deriv n μ / deriv p μ) = κ' μ
    rw [hκ', hnμ, hdnμ]
  have hvsub : varN μ = (∫ N, (count N) ^ 2 ∂law μ) - (mean μ) ^ 2 := variance_eq_sub hmem
  have hvarμ : varN μ = v μ := by
    rw [hvsub, hint, hmeanμ, hv]
  refine ⟨hΞpos, hprob, hmem, fun N => by rw [hreal N, hP], hnμ ▸ hp1, hmeanμ ▸ hp2,
    hdm.congr_of_eventuallyEq hmeanEv, hdn.congr_of_eventuallyEq hnEv, hvsub,
    by rw [hvarμ, hdmean]; exact hm2, hnμ ▸ hnpos, hvarμ ▸ hvpos, hκμ ▸ hκpos,
    by rw [hκμ, hk1, hnμ, hdnμ]; ring, by rw [hvarμ, hk2, hmeanμ, hnμ, hκμ]; ring,
    by rw [hvarμ, hmeanμ, hκμ]; exact hk3, fun q₁ hq₁ hQq => ?_⟩
  obtain ⟨hpois, -, hvgas, hκgas⟩ := hgas q₁ hq₁ hQq
  refine ⟨?_, by rw [hvarμ, hmeanμ]; exact hvgas, by rw [hκμ, hκgas, hnμ]; ring⟩
  rw [hlaw μ, poissonMeasure]
  congr 1
  ext1 N
  rw [hpois N, Real.coe_toNNReal _ (by positivity), hβ]

end WantedExt.Chemistry
