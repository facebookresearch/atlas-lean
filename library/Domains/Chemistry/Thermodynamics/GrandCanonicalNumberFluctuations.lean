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
state. The classical ideal gas gives the Poisson law.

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

/-- **Particle-number fluctuations and isothermal compressibility.** Let `k, T, V > 0` and let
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
theorem grandCanonical_numberVariance_eq_compressibility {k T V : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hV : 0 < V) (Q : ℕ → ℝ) (hQ0 : Q 0 = 1) (hQ : ∀ N, 0 ≤ Q N)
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

end

end Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations
