/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.SizeDependentSplitting

/-!
# Observability threshold of real-time PCR

The branching-process model of real-time (quantitative) PCR of Chigansky, Jagers and Klebaner.
With `Z n` DNA molecules after `n` cycles, each molecule is replicated in cycle `n + 1` with the
Michaelis–Menten probability `v K / (K + Z n)`, where `v ∈ (0, 1]` is the maximal replication
efficiency and `K` the Michaelis–Menten constant. The counts are realized, as in the source's
coupling, from an array `U n j` of independent variables uniform on `[0, 1]`: molecule `j < Z n`
replicates exactly when `U n j ≤ v K / (K + Z n)`. The density process is `X n = Z n / K`, and
`f x = x + v x / (1 + x)` is its mean map.

## Main definitions

* `replicationProb v K z = v K / (K + z)`.
* `moleculeCount v K U z₀`, the molecule counts, and `density v K U z₀ n = moleculeCount / K`.
* `meanMap v x = x + v x / (1 + x)`, the map `f` of the source.
* `limitFunction v x`, the limit `H x` of `f^[n] (x / (1 + v) ^ n)`.

## Main results

In the probabilistic results `U` is an array of independent variables uniform on `[0, 1]`
under a probability measure `μ`.

* `setIntegral_density_succ`: for `0 ≤ v ≤ 1` and `K > 0`,
  `E(X (n + 1); Z n = z) = f (z / K) P(Z n = z)`.
* `tendstoInMeasure_density`: for `0 ≤ v ≤ 1` and initial counts with `z₀ K / K → x₀`, the
  fixed-horizon law of large numbers `X n → f^[n] x₀` in probability as `K → ∞` (Theorem 1 of
  the source); `tendstoInMeasure_density_const`: `X n → 0` for a fixed initial count.
* `moleculeCount_le_linear`: for `v ≥ 0` and `K > 0` the counts never exceed those of the
  linear replication process with constant probability `v`.
* `abs_meanMap_iterate_sub_le`: for `v ≥ 0` and `x, y ≥ 0`,
  `|f^[n] x - f^[n] y| ≤ (1 + v) ^ n |x - y|`.
* `tendsto_limitFunction`, `limitFunction_bounds`, `abs_limitFunction_sub_le`,
  `continuousOn_limitFunction`, `limitFunction_mul`, `limitFunction_pow_mul`: for `v ≥ 0` the
  limit `H x` exists for `x ≥ 0`, satisfies `x - x ^ 2 / (1 + v) ≤ H x ≤ x`, is `1`-Lipschitz
  and continuous on `[0, ∞)`, and solves Schröder's equation `H ((1 + v) x) = f (H x)`.
* `strictMonoOn_limitFunction`, `strictMono_limitFunction_zpow`: for `v > 0`, `H` is strictly
  increasing on `[0, ∞)`, and for `x > 0` the sequence `k ↦ H ((1 + v) ^ k x)`, `k ∈ ℤ`, is
  strictly increasing.
* `limitSequence_of_one`: for `v = 1` and `z₀ ≥ 1`, almost surely the limit entries
  `H (2 ^ k W)` are the positive reals `H (2 ^ k z₀)`.
* `limitSequence_continuous`: for `0 < v < 1` and `z₀ ≥ 1` the limit sequence is almost surely
  strictly increasing, and each entry has an atomless law and positive variance.

## References

* P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when
  does it show?", *Journal of Mathematical Biology* 76(3) (2018), 679–695, Mathematical setup
  (Eqs. (1)–(5), Theorem 1), The limit function H(x) (Eqs. (7)–(10)) and Proofs (Eq. (19) and
  the bound `|f_n(x) - f_n(y)| ≤ b^n |x - y|`). https://doi.org/10.1007/s00285-017-1154-1
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathlibExt.Probability.SizeDependentSplitting

namespace Domains.Biology.Biochemistry.PCRObservabilityThreshold

variable {Ω : Type*}

/-- **Michaelis–Menten replication probability of a DNA molecule.** With maximal replication
efficiency `v` and Michaelis–Menten constant `K`, a molecule present among `z` molecules is
replicated with probability `replicationProb v K z = v K / (K + z)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Introduction (`p(z) = C/(K + z)` with
`C = vK`) and Mathematical setup, display after Eq. (1),
https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def replicationProb (v K : ℝ) (z : ℕ) : ℝ := v * K / (K + z)

/-- **Molecule counts of the PCR branching process.** `moleculeCount v K U z₀` is the
size-dependent splitting process started from `z₀` molecules with splitting probability
`replicationProb v K`: `moleculeCount v K U z₀ (n + 1) = Z + #{j < Z | U n j ≤ v K / (K + Z)}`
with `Z = moleculeCount v K U z₀ n`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (1), and
Proofs, proof of Theorem 2 (coupling construction), https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def moleculeCount (v K : ℝ) (U : ℕ → ℕ → Ω → ℝ) (z₀ : ℕ) : ℕ → Ω → ℕ :=
  process (replicationProb v K) U z₀

/-- **Density process of real-time PCR.** `density v K U z₀ n ω = moleculeCount v K U z₀ n ω / K`,
the number of molecules after `n` cycles divided by the Michaelis–Menten constant.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the density
process `X_n = Z_n / K` before Eq. (2), https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def density (v K : ℝ) (U : ℕ → ℕ → Ω → ℝ) (z₀ n : ℕ) (ω : Ω) : ℝ :=
  moleculeCount v K U z₀ n ω / K

/-- **Mean map of the PCR density process.** `meanMap v x = x + v x / (1 + x)`, with Lean's
convention `v x / 0 = 0` at `x = -1`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (2),
https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def meanMap (v x : ℝ) : ℝ := x + v * x / (1 + x)

/-- **Limit function of rescaled iterates of the mean map.** With `b = 1 + v`,
`limitFunction v x = limUnder atTop (fun n ↦ (meanMap v)^[n] (x / b ^ n))`; where the sequence
does not converge, `limUnder` returns an unspecified value.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (5),
https://doi.org/10.1007/s00285-017-1154-1. -/
noncomputable def limitFunction (v x : ℝ) : ℝ :=
  limUnder atTop fun n => (meanMap v)^[n] (x / (1 + v) ^ n)

/-! ### The replication probability and the mean map -/

/-- **Replication probability as a function of the density.** For `K > 0`,
`replicationProb v K z = v / (1 + z / K)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, display after
Eq. (1) and Eq. (12), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem replicationProb_eq_div (v : ℝ) {K : ℝ} (hK : 0 < K) (z : ℕ) :
    replicationProb v K z = v / (1 + z / K) := by
  unfold replicationProb
  have : (0 : ℝ) < K + z := by positivity
  field_simp

/-- **Replication probabilities lie between zero and the efficiency.** For
`v ≥ 0` and `K > 0`, `0 ≤ replicationProb v K z ≤ v` for every `z`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2
(`vK/(K + Z_{n-1}) < v`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem replicationProb_mem_Icc {v K : ℝ} (hv0 : 0 ≤ v) (hK : 0 < K) (z : ℕ) :
    0 ≤ replicationProb v K z ∧ replicationProb v K z ≤ v := by
  unfold replicationProb
  have h : (0 : ℝ) < K + z := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h]
  nlinarith [Nat.cast_nonneg (α := ℝ) z]

private lemma meanMap_eq_mul (v x : ℝ) : meanMap v x = x * (1 + v / (1 + x)) := by
  unfold meanMap
  rw [mul_add, mul_one, mul_div_assoc', mul_comm x v]

/-- **Second form of the PCR mean map.** For `x ≠ -1`,
`meanMap v x = (1 + v) x - v x ^ 2 / (1 + x)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), Eq. (7),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem meanMap_eq_sub (v : ℝ) {x : ℝ} (hx : 1 + x ≠ 0) :
    meanMap v x = (1 + v) * x - v * x ^ 2 / (1 + x) := by
  unfold meanMap
  field_simp
  ring

/-- **Zero is a fixed point of the PCR mean map.** `(meanMap v)^[n] 0 = 0` for every `n`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, after Theorem 1
(`f(0) = 0`, so `f_n(0) = 0`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem meanMap_iterate_zero (v : ℝ) (n : ℕ) : (meanMap v)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp [meanMap]

private lemma meanMap_nonneg {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) : 0 ≤ meanMap v x := by
  unfold meanMap; positivity

private lemma meanMap_le {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) : meanMap v x ≤ (1 + v) * x := by
  unfold meanMap
  have : v * x / (1 + x) ≤ v * x := div_le_self (by positivity) (by linarith)
  linarith

private lemma sub_le_meanMap {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    (1 + v) * x - v * x ^ 2 ≤ meanMap v x := by
  rw [meanMap_eq_sub v (by linarith)]
  have : v * x ^ 2 / (1 + x) ≤ v * x ^ 2 := div_le_self (by positivity) (by linarith)
  linarith

private lemma meanMap_sub {v x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    meanMap v x - meanMap v y = (x - y) * (1 + v / ((1 + x) * (1 + y))) := by
  unfold meanMap
  have h1 : (1 + x) ≠ 0 := (by linarith : (0 : ℝ) < 1 + x).ne'
  have h2 : (1 + y) ≠ 0 := (by linarith : (0 : ℝ) < 1 + y).ne'
  field_simp
  ring

private lemma strictMonoOn_meanMap {v : ℝ} (hv : 0 ≤ v) : StrictMonoOn (meanMap v) (Ici 0) := by
  intro x hx y hy hxy
  have h := meanMap_sub (v := v) (mem_Ici.1 hy) (mem_Ici.1 hx)
  have : 0 ≤ v / ((1 + y) * (1 + x)) := by
    have := mem_Ici.1 hx; have := mem_Ici.1 hy; positivity
  nlinarith

private lemma mapsTo_meanMap {v : ℝ} (hv : 0 ≤ v) : MapsTo (meanMap v) (Ici 0) (Ici 0) :=
  fun _ hx => meanMap_nonneg hv hx

private lemma meanMap_iterate_nonneg {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (meanMap v)^[n] x :=
  (mapsTo_meanMap hv).iterate n hx

private lemma strictMonoOn_meanMap_iterate {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    StrictMonoOn (meanMap v)^[n] (Ici 0) := by
  induction n with
  | zero => exact strictMono_id.strictMonoOn _
  | succ n ih =>
    rw [Function.iterate_succ']
    exact (strictMonoOn_meanMap hv).comp ih ((mapsTo_meanMap hv).iterate n)

private lemma meanMap_iterate_le {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (n : ℕ) :
    (meanMap v)^[n] x ≤ (1 + v) ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc meanMap v ((meanMap v)^[n] x) ≤ (1 + v) * (meanMap v)^[n] x :=
          meanMap_le hv (meanMap_iterate_nonneg hv hx n)
      _ ≤ (1 + v) * ((1 + v) ^ n * x) := by gcongr
      _ = (1 + v) ^ n * (1 + v) * x := by ring

private lemma continuousAt_meanMap (v : ℝ) {x : ℝ} (hx : 0 ≤ x) : ContinuousAt (meanMap v) x := by
  unfold meanMap
  have : (1 + x) ≠ 0 := (by linarith : (0 : ℝ) < 1 + x).ne'
  fun_prop (disch := assumption)

/-- For `v ≥ 0`, applying the PCR mean map to nonnegative inputs preserves and reflects
convergence to a nonnegative point `x`, with corresponding image limit `meanMap v x`. -/
theorem tendsto_meanMap_iff {ι : Type*} {l : Filter ι} {u : ι → ℝ} {v x : ℝ}
    (hv : 0 ≤ v) (hu : ∀ i, 0 ≤ u i) (hx : 0 ≤ x) :
    Tendsto (fun i => meanMap v (u i)) l (𝓝 (meanMap v x)) ↔ Tendsto u l (𝓝 x) := by
  refine ⟨fun h => ?_, fun h => (continuousAt_meanMap v hx).tendsto.comp h⟩
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) h
  rw [Real.dist_eq, Real.dist_eq, meanMap_sub (hu i) hx, abs_mul]
  have hi := hu i
  exact le_mul_of_one_le_right (abs_nonneg _) <|
    (le_add_of_nonneg_right (by positivity)).trans (le_abs_self _)

/-- **Lipschitz bound for iterates of the mean map.** For `v ≥ 0` and `x, y ≥ 0`,
`|(meanMap v)^[n] x - (meanMap v)^[n] y| ≤ (1 + v) ^ n |x - y|` for every `n`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2, after
Eq. (19) (`|f_n(x) - f_n(y)| ≤ b^n |x - y|`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem abs_meanMap_iterate_sub_le {v x y : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    |(meanMap v)^[n] x - (meanMap v)^[n] y| ≤ (1 + v) ^ n * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', meanMap_sub
      (meanMap_iterate_nonneg hv hx n) (meanMap_iterate_nonneg hv hy n), abs_mul, pow_succ]
    have hx' := meanMap_iterate_nonneg hv hx n
    have hy' := meanMap_iterate_nonneg hv hy n
    have h0 : 0 ≤ v / ((1 + (meanMap v)^[n] x) * (1 + (meanMap v)^[n] y)) := by positivity
    have h1 : v / ((1 + (meanMap v)^[n] x) * (1 + (meanMap v)^[n] y)) ≤ v :=
      div_le_self hv (by nlinarith)
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + v / ((1 + (meanMap v)^[n] x) *
      (1 + (meanMap v)^[n] y)))]
    calc |(meanMap v)^[n] x - (meanMap v)^[n] y| *
          (1 + v / ((1 + (meanMap v)^[n] x) * (1 + (meanMap v)^[n] y)))
        ≤ ((1 + v) ^ n * |x - y|) * (1 + v) := by
          gcongr
      _ = (1 + v) ^ n * (1 + v) * |x - y| := by ring

/-! ### The PCR process -/

/-- **The PCR counts are dominated by the linear replication process.** For `v ≥ 0` and
`K > 0`, driven by the same array `U`, `moleculeCount v K U z₀ n ω ≤ process (fun _ ↦ v) U z₀ n ω`
for every cycle `n` and every `ω`: the process in which every molecule replicates with the
constant probability `v` is always at least as large.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2
(`Z_n ≤ Y_n` for all `n`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem moleculeCount_le_linear {U : ℕ → ℕ → Ω → ℝ} {v K : ℝ} (hv0 : 0 ≤ v) (hK : 0 < K)
    (z₀ n : ℕ) (ω : Ω) :
    moleculeCount v K U z₀ n ω ≤ process (fun _ => v) U z₀ n ω :=
  process_mono U (fun z _ _ => (replicationProb_mem_Icc hv0 hK z).2) le_rfl n ω

section Probability

variable [MeasurableSpace Ω] {μ : Measure Ω} {U : ℕ → ℕ → Ω → ℝ}

/-- **Conditional mean of the next density.** Let `U` be an array of independent variables
uniform on `[0, 1]` under a probability measure `μ`, let `0 ≤ v ≤ 1` and `K > 0`. Then on the
event `{moleculeCount v K U z₀ n = z}` the next density has integral
`meanMap v (z / K) μ.real {moleculeCount v K U z₀ n = z}`: given `X n = x`, `X (n + 1)` has
mean `f x`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (2) and the
display after it, https://doi.org/10.1007/s00285-017-1154-1. -/
theorem setIntegral_density_succ [IsProbabilityMeasure μ] (hU : IsUniformArray U μ) {v K : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hK : 0 < K) (z₀ n z : ℕ) :
    ∫ ω in moleculeCount v K U z₀ n ⁻¹' {z}, density v K U z₀ (n + 1) ω ∂μ =
      meanMap v (z / K) * μ.real (moleculeCount v K U z₀ n ⁻¹' {z}) := by
  have hp : ∀ z, replicationProb v K z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨(replicationProb_mem_Icc hv0 hK z).1, (replicationProb_mem_Icc hv0 hK z).2.trans hv1⟩
  unfold density
  rw [integral_div]
  unfold moleculeCount
  rw [setIntegral_process_succ hU hp z₀ n z, replicationProb, meanMap]
  have : (0 : ℝ) < K + z := by positivity
  field_simp

/-- **Fixed-horizon law of large numbers for real-time PCR.** Let `U` be an array of independent
variables uniform on `[0, 1]` under a probability measure `μ` and `0 ≤ v ≤ 1`. Let the initial
counts `z₀ K` satisfy `z₀ K / K → x₀` as `K → ∞`. Then for every cycle `n`, the density
`density v K U (z₀ K) n` converges in probability, as `K → ∞`, to `(meanMap v)^[n] x₀`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Theorem 1,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem tendstoInMeasure_density [IsProbabilityMeasure μ] (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {z₀ : ℝ → ℕ} {x₀ : ℝ}
    (h0 : Tendsto (fun K => (z₀ K : ℝ) / K) atTop (𝓝 x₀)) (n : ℕ) :
    TendstoInMeasure μ (fun K => density v K U (z₀ K) n) atTop
      (fun _ => (meanMap v)^[n] x₀) := by
  have hg : ∀ x : ℝ, 0 ≤ x → v / (1 + x) ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by positivity, (div_le_self hv0 (by linarith)).trans hv1⟩
  have hgc : ContinuousOn (fun x : ℝ => v / (1 + x)) (Ici 0) := fun x hx =>
    (continuousAt_const.div (continuousAt_const.add continuousAt_id)
      (show (1 : ℝ) + x ≠ 0 by linarith [mem_Ici.1 hx])).continuousWithinAt
  have hgen := MathlibExt.Probability.SizeDependentSplitting.tendstoInMeasure_density hU hg hgc
    h0 n
  have hF : (fun x : ℝ => x * (1 + v / (1 + x))) = meanMap v := by
    funext x
    exact (meanMap_eq_mul v x).symm
  rw [hF] at hgen
  rw [tendstoInMeasure_iff_dist] at hgen ⊢
  intro ε hε
  refine (hgen ε hε).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hp : (fun z : ℕ => v / (1 + (z : ℝ) / K)) = replicationProb v K := by
    funext z
    exact (replicationProb_eq_div v hK z).symm
  simp only [density, moleculeCount, hp]

/-- **Fixed-cycle densities vanish for a fixed initial count.** Let `U` be an array of
independent variables uniform on `[0, 1]` under a probability measure `μ` and `0 ≤ v ≤ 1`. For a
fixed initial count `z₀` and every cycle `n`, `density v K U z₀ n → 0` in probability as
`K → ∞`: at any fixed number of cycles the reaction is not observable in the limit.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, the paragraph
after Theorem 1, https://doi.org/10.1007/s00285-017-1154-1. -/
theorem tendstoInMeasure_density_const [IsProbabilityMeasure μ] (hU : IsUniformArray U μ)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (z₀ n : ℕ) :
    TendstoInMeasure μ (fun K => density v K U z₀ n) atTop (fun _ => 0) := by
  have h0 : Tendsto (fun K : ℝ => ((fun _ : ℝ => z₀) K : ℝ) / K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h := tendstoInMeasure_density hU hv0 hv1 h0 n
  rw [meanMap_iterate_zero] at h
  exact h

end Probability

/-! ### The limit function `H` -/

private lemma approx_antitone {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Antitone fun n : ℕ => (meanMap v)^[n] (x / (1 + v) ^ n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hb : 0 < 1 + v := by linarith
  rw [Function.iterate_succ_apply]
  refine (strictMonoOn_meanMap_iterate hv n).monotoneOn
    (meanMap_nonneg hv (by positivity)) (by positivity : (0 : ℝ) ≤ x / (1 + v) ^ n) ?_
  calc meanMap v (x / (1 + v) ^ (n + 1)) ≤ (1 + v) * (x / (1 + v) ^ (n + 1)) :=
        meanMap_le hv (by positivity)
    _ = x / (1 + v) ^ n := by rw [pow_succ]; field_simp

/-- **Existence of the PCR limit function.** For `v ≥ 0` and `x ≥ 0`, the sequence
`(meanMap v)^[n] (x / (1 + v) ^ n)` is nonincreasing in `n` and converges to
`limitFunction v x`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), Existence,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem tendsto_limitFunction {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    Antitone (fun n : ℕ => (meanMap v)^[n] (x / (1 + v) ^ n)) ∧
      Tendsto (fun n : ℕ => (meanMap v)^[n] (x / (1 + v) ^ n)) atTop
        (𝓝 (limitFunction v x)) := by
  refine ⟨approx_antitone hv hx, ?_⟩
  have hb : 0 < 1 + v := by linarith
  have h := tendsto_atTop_ciInf (approx_antitone hv hx)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact meanMap_iterate_nonneg hv (by positivity) n⟩
  unfold limitFunction
  rwa [h.limUnder_eq]

private lemma iterate_lower {v y : ℝ} (hv : 0 ≤ v) (hy : 0 ≤ y) (n : ℕ) :
    (1 + v) ^ n * y - y ^ 2 * (1 + v) ^ n * ((1 + v) ^ n - 1) / (1 + v) ≤ (meanMap v)^[n] y := by
  have hb : 0 < 1 + v := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := meanMap_iterate_nonneg hv hy n
    have hle := meanMap_iterate_le hv hy n
    have h1 := sub_le_meanMap hv ha
    have h2 : ((meanMap v)^[n] y) ^ 2 ≤ ((1 + v) ^ n * y) ^ 2 := pow_le_pow_left₀ ha hle 2
    have h3 : v * ((meanMap v)^[n] y) ^ 2 ≤ v * ((1 + v) ^ n * y) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 hv
    have h4 := mul_le_mul_of_nonneg_left ih hb.le
    have key : (1 + v) ^ (n + 1) * y - y ^ 2 * (1 + v) ^ (n + 1) * ((1 + v) ^ (n + 1) - 1) /
        (1 + v) = (1 + v) * ((1 + v) ^ n * y - y ^ 2 * (1 + v) ^ n * ((1 + v) ^ n - 1) /
          (1 + v)) - v * ((1 + v) ^ n * y) ^ 2 := by
      field_simp
      ring
    rw [Function.iterate_succ_apply', key]
    linarith

/-- **Quadratic bounds on the PCR limit function.** For `v ≥ 0` and `x ≥ 0`,
`x - x ^ 2 / (1 + v) ≤ limitFunction v x ≤ x`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), The functional
equation, after Eq. (10) (the bounds `f_i(x) ≤ b^i x` and `f_n(x b^{-n}) ≥ x - x^2`),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem limitFunction_bounds {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    x - x ^ 2 / (1 + v) ≤ limitFunction v x ∧ limitFunction v x ≤ x := by
  have hb : 0 < 1 + v := by linarith
  have ht := (tendsto_limitFunction hv hx).2
  constructor
  · refine ge_of_tendsto' ht fun n => ?_
    have hbn : 0 < (1 + v) ^ n := by positivity
    have hl := iterate_lower hv (by positivity : (0 : ℝ) ≤ x / (1 + v) ^ n) n
    have hle : x - x ^ 2 / (1 + v) ≤ (1 + v) ^ n * (x / (1 + v) ^ n) -
        (x / (1 + v) ^ n) ^ 2 * (1 + v) ^ n * ((1 + v) ^ n - 1) / (1 + v) := by
      have heq : (1 + v) ^ n * (x / (1 + v) ^ n) -
          (x / (1 + v) ^ n) ^ 2 * (1 + v) ^ n * ((1 + v) ^ n - 1) / (1 + v) =
          x - x ^ 2 / (1 + v) + x ^ 2 / ((1 + v) * (1 + v) ^ n) := by
        field_simp
        ring
      rw [heq]
      have : 0 ≤ x ^ 2 / ((1 + v) * (1 + v) ^ n) := by positivity
      linarith
    linarith
  · refine le_of_tendsto' ht fun n => ?_
    have hbn : 0 < (1 + v) ^ n := by positivity
    calc (meanMap v)^[n] (x / (1 + v) ^ n) ≤ (1 + v) ^ n * (x / (1 + v) ^ n) :=
          meanMap_iterate_le hv (by positivity) n
      _ = x := by field_simp

/-- **The PCR limit function vanishes at zero.** `limitFunction v 0 = 0` for `v ≥ 0`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Eq. (5),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem limitFunction_zero {v : ℝ} (hv : 0 ≤ v) : limitFunction v 0 = 0 := by
  have h := limitFunction_bounds hv le_rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at h
  exact le_antisymm h.2 h.1

/-- **The PCR limit function is 1-Lipschitz.** For `v ≥ 0` and `x, y ≥ 0`,
`|limitFunction v x - limitFunction v y| ≤ |x - y|`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), Continuity,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem abs_limitFunction_sub_le {v x y : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |limitFunction v x - limitFunction v y| ≤ |x - y| := by
  have hb : 0 < 1 + v := by linarith
  refine le_of_tendsto' (((tendsto_limitFunction hv hx).2.sub
    (tendsto_limitFunction hv hy).2).abs) fun n => ?_
  have hbn : 0 < (1 + v) ^ n := by positivity
  calc |(meanMap v)^[n] (x / (1 + v) ^ n) - (meanMap v)^[n] (y / (1 + v) ^ n)|
      ≤ (1 + v) ^ n * |x / (1 + v) ^ n - y / (1 + v) ^ n| :=
        abs_meanMap_iterate_sub_le hv (by positivity) (by positivity) n
    _ = |x - y| := by
        rw [← sub_div, abs_div, abs_of_pos hbn]
        field_simp

/-- **Continuity of the PCR limit function.** For `v ≥ 0`, `limitFunction v` is continuous on
`[0, ∞)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), Continuity,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem continuousOn_limitFunction {v : ℝ} (hv : 0 ≤ v) : ContinuousOn (limitFunction v) (Ici 0) :=
  (LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_limitFunction_sub_le hv hx hy).continuousOn

private lemma limitFunction_nonneg {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) : 0 ≤ limitFunction v x :=
  ge_of_tendsto' (tendsto_limitFunction hv hx).2 fun n =>
    meanMap_iterate_nonneg hv (by have : 0 < 1 + v := (by linarith); positivity) n

/-- **Schröder's functional equation for the PCR limit function.** For `v ≥ 0` and `x ≥ 0`,
`limitFunction v ((1 + v) x) = meanMap v (limitFunction v x)`, that is `H (b x) = f (H x)` with
`b = 1 + v`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), The functional
equation, Eq. (9) (`H(x) = f(H(x/b))`), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem limitFunction_mul {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    limitFunction v ((1 + v) * x) = meanMap v (limitFunction v x) := by
  have hb : 0 < 1 + v := by linarith
  have h1 := (tendsto_limitFunction hv (by positivity : 0 ≤ (1 + v) * x)).2.comp
    (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n : ℕ => meanMap v ((meanMap v)^[n] (x / (1 + v) ^ n))) atTop
      (𝓝 (meanMap v (limitFunction v x))) :=
    (continuousAt_meanMap v (limitFunction_nonneg hv hx)).tendsto.comp
      (tendsto_limitFunction hv hx).2
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply]
  rw [Function.iterate_succ_apply', pow_succ]
  congr 2
  field_simp

/-- **Iterated Schröder equation for the PCR limit function.** For `v ≥ 0`, `x ≥ 0` and every `k`,
`limitFunction v ((1 + v) ^ k x) = (meanMap v)^[k] (limitFunction v x)`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), Eq. (9), and
The relation to actual observations (`κ_j = H(W(z) b^{τ+j})`),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem limitFunction_pow_mul {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) (k : ℕ) :
    limitFunction v ((1 + v) ^ k * x) = (meanMap v)^[k] (limitFunction v x) := by
  have hb : 0 < 1 + v := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm ((1 + v) ^ k) (1 + v), mul_assoc,
      limitFunction_mul hv (by positivity)]

/-- **The PCR limit function is strictly increasing.** For `v > 0`, `limitFunction v` is strictly
increasing on `[0, ∞)`; in particular `limitFunction v x > 0` for `x > 0`.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, The limit function H(x), Monotonicity,
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem strictMonoOn_limitFunction {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (limitFunction v) (Ici 0) ∧ ∀ x, 0 < x → 0 < limitFunction v x := by
  have hb : 1 < 1 + v := by linarith
  have hb0 : 0 < 1 + v := by linarith
  have hmono : MonotoneOn (limitFunction v) (Ici 0) := by
    intro y hy x hx hyx
    refine le_of_tendsto_of_tendsto' (tendsto_limitFunction hv.le hy).2
      (tendsto_limitFunction hv.le hx).2 fun n => ?_
    have hbn : 0 < (1 + v) ^ n := by positivity
    exact (strictMonoOn_meanMap_iterate hv.le n).monotoneOn
      (mem_Ici.2 (by have := mem_Ici.1 hy; positivity))
      (mem_Ici.2 (by have := mem_Ici.1 hx; positivity))
      (div_le_div_of_nonneg_right hyx hbn.le)
  have hstrict : StrictMonoOn (limitFunction v) (Ici 0) := by
    intro y hy x hx hyx
    have hy0 := mem_Ici.1 hy
    have hx0 : 0 < x := lt_of_le_of_lt hy0 hyx
    refine lt_of_le_of_ne (hmono hy hx hyx.le) fun heq => ?_
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < (x - y) / x ^ 2 by
      have : 0 < x - y := by linarith
      positivity) (show 1 / (1 + v) < 1 by rw [div_lt_one hb0]; exact hb)
    have hbn : 0 < (1 + v) ^ n := by positivity
    have hxn : 0 ≤ x / (1 + v) ^ n := by positivity
    have hyn : 0 ≤ y / (1 + v) ^ n := by positivity
    have hx' : limitFunction v x = (meanMap v)^[n] (limitFunction v (x / (1 + v) ^ n)) := by
      rw [← limitFunction_pow_mul hv.le hxn, mul_div_cancel₀ _ hbn.ne']
    have hy' : limitFunction v y = (meanMap v)^[n] (limitFunction v (y / (1 + v) ^ n)) := by
      rw [← limitFunction_pow_mul hv.le hyn, mul_div_cancel₀ _ hbn.ne']
    have hinj := (strictMonoOn_meanMap_iterate hv.le n).injOn
      (limitFunction_nonneg hv.le hyn) (limitFunction_nonneg hv.le hxn)
      (by rw [← hx', ← hy', heq])
    have hlow := (limitFunction_bounds hv.le hxn).1
    have hup := (limitFunction_bounds hv.le hyn).2
    rw [← hinj] at hlow
    have hcomb : x / (1 + v) ^ n - (x / (1 + v) ^ n) ^ 2 / (1 + v) ≤ y / (1 + v) ^ n :=
      hlow.trans hup
    have hkey : x - y ≤ x ^ 2 * (1 / (1 + v)) ^ n := by
      have h1 : (x / (1 + v) ^ n) ^ 2 / (1 + v) ≤ x ^ 2 / ((1 + v) ^ n * (1 + v) ^ n) := by
        calc (x / (1 + v) ^ n) ^ 2 / (1 + v) ≤ (x / (1 + v) ^ n) ^ 2 :=
              div_le_self (sq_nonneg _) hb.le
          _ = x ^ 2 / ((1 + v) ^ n * (1 + v) ^ n) := by rw [div_pow, sq ((1 + v) ^ n)]
      have h2 : x / (1 + v) ^ n - y / (1 + v) ^ n ≤ x ^ 2 / ((1 + v) ^ n * (1 + v) ^ n) := by
        linarith
      have e1 : x / (1 + v) ^ n - y / (1 + v) ^ n = (x - y) / (1 + v) ^ n := by ring
      have e2 : x ^ 2 / ((1 + v) ^ n * (1 + v) ^ n) = (x ^ 2 / (1 + v) ^ n) / (1 + v) ^ n := by
        rw [div_div]
      rw [e1, e2] at h2
      have h3 : x - y ≤ x ^ 2 / (1 + v) ^ n := (div_le_div_iff_of_pos_right hbn).1 h2
      rw [one_div_pow, mul_one_div]
      exact h3
    have : x ^ 2 * (1 / (1 + v)) ^ n < x - y := by
      rw [mul_comm]
      exact (lt_div_iff₀ (by positivity)).1 hn
    linarith
  refine ⟨hstrict, fun x hx => ?_⟩
  have := hstrict (mem_Ici.2 le_rfl) (mem_Ici.2 hx.le) hx
  rwa [limitFunction_zero hv.le] at this

/-- **Strict increase of the PCR limit sequence.** For `v > 0` and `x > 0`, the sequence
`k ↦ limitFunction v ((1 + v) ^ k x)`, indexed by `k ∈ ℤ`, is strictly increasing.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 2 ("The
limits increase strictly with respect to n"), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem strictMono_limitFunction_zpow {v x : ℝ} (hv : 0 < v) (hx : 0 < x) :
    StrictMono fun k : ℤ => limitFunction v ((1 + v) ^ k * x) := by
  have hb : 1 < 1 + v := by linarith
  have hb0 : 0 < 1 + v := by linarith
  intro k l hkl
  refine (strictMonoOn_limitFunction hv).1 (mem_Ici.2 (by positivity)) (mem_Ici.2 (by positivity))
    ?_
  exact mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ hb hkl) hx

section RemarkOne

variable [MeasurableSpace Ω] {μ : Measure Ω} {U : ℕ → ℕ → Ω → ℝ}

/-- **Deterministic limit sequence when every molecule replicates.** Let `U` be an array of
independent variables uniform on `[0, 1]` under `μ` and let the initial count satisfy `z₀ ≥ 1`.
For `v = 1`, almost surely, for every `k ∈ ℤ`,
`limitFunction 1 ((1 + 1) ^ k linearLimit 1 U z₀) = limitFunction 1 (2 ^ k z₀)`, and this value
is positive: the limit entries are positive reals that do not depend on the randomness.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 1 and
Remark 2 ("if v = 1 they are positive reals"), https://doi.org/10.1007/s00285-017-1154-1. -/
theorem limitSequence_of_one (hU : IsUniformArray U μ) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    ∀ᵐ ω ∂μ, ∀ k : ℤ, limitFunction 1 ((1 + 1) ^ k * linearLimit 1 U z₀ ω) =
      limitFunction 1 (2 ^ k * z₀) ∧ 0 < limitFunction 1 (2 ^ k * z₀) := by
  filter_upwards [linearLimit_ae_eq_of_one hU z₀] with ω hω k
  rw [hω, one_add_one_eq_two]
  refine ⟨rfl, (strictMonoOn_limitFunction one_pos).2 _ ?_⟩
  exact mul_pos (zpow_pos two_pos k) (by exact_mod_cast hz₀)

end RemarkOne

/-- **Continuous strictly increasing entries of the PCR limit sequence.** Let $U$ be an array of
independent variables uniform on $[0, 1]$ under a probability measure $\mu$, let $0 < v < 1$ and let
the initial count satisfy $z_0 \ge 1$. Then, for $\mu$-almost every $\omega$, the sequence
`k ↦ limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω)`, $k \in \mathbb{Z}$, is strictly
increasing, and for every $k$ its entry has $\mu\{\text{entry} = x\} = 0$ for every real $x$ and
positive variance.

Source: P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and
when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Mathematical setup, Remark 2, and The
relation to actual observations (strictly increasing trajectories with continuous entries),
https://doi.org/10.1007/s00285-017-1154-1. -/
theorem limitSequence_continuous {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ} (hU : IsUniformArray U μ) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) {z₀ : ℕ} (hz₀ : 1 ≤ z₀) :
    (∀ᵐ ω ∂μ, StrictMono fun k : ℤ => limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω)) ∧
      ∀ k : ℤ, (∀ x : ℝ, μ {ω | limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω) = x} = 0) ∧
        0 < Var[fun ω => limitFunction v ((1 + v) ^ k * linearLimit v U z₀ ω); μ] := by
  obtain ⟨hW, hWpos, hWAtom⟩ := linearLimit_properties hU hv0 hv1 hz₀
  refine ⟨hWpos.mono fun _ hω => strictMono_limitFunction_zpow hv0 hω, fun k => ?_⟩
  let W := linearLimit v U z₀
  let c : ℝ := (1 + v) ^ k
  let Y : Ω → ℝ := fun ω => limitFunction v (c * W ω)
  have hc : 0 < c := by dsimp [c]; positivity
  have hAtom : ∀ x : ℝ, μ {ω | Y ω = x} = 0 := by
    intro x
    suffices h : ∀ᵐ ω ∂μ, Y ω ≠ x by
      simpa only [ne_eq, not_not] using ae_iff.mp h
    by_cases hx : ∃ y : ℝ, 0 < y ∧ limitFunction v (c * y) = x
    · obtain ⟨y, hy0, hy⟩ := hx
      have hne : ∀ᵐ ω ∂μ, W ω ≠ y := ae_iff.mpr (by
        simpa only [ne_eq, not_not, W] using hWAtom y)
      filter_upwards [hWpos, hne] with ω hw hn he
      have eq := (strictMonoOn_limitFunction hv0).1.injOn
        (show c * W ω ∈ Ici 0 from (mul_pos hc hw).le)
        (show c * y ∈ Ici 0 from (mul_pos hc hy0).le)
        (he.trans hy.symm)
      exact hn (mul_right_inj' hc.ne' |>.1 eq)
    · filter_upwards [hWpos] with ω hw he
      exact hx ⟨W ω, hw, he⟩
  refine ⟨hAtom, ?_⟩
  have hScale : MemLp (fun ω => c * W ω) 2 μ := hW.const_mul c
  have hClamp : Continuous (fun x : ℝ => limitFunction v (max 0 x)) :=
    (continuousOn_limitFunction hv0.le).comp_continuous (continuous_const.max continuous_id)
      (fun x => le_max_left 0 x)
  have hMeas : AEMeasurable Y μ := by
    refine (hClamp.measurable.comp_aemeasurable hScale.aemeasurable).congr ?_
    filter_upwards [hWpos] with ω hω
    have hw : 0 < W ω := hω
    change limitFunction v (max 0 (c * W ω)) = limitFunction v (c * W ω)
    rw [max_eq_right (mul_pos hc hw).le]
  have hY : MemLp Y 2 μ := hScale.mono' hMeas.aestronglyMeasurable (by
    filter_upwards [hWpos] with ω hω
    have hpos : 0 ≤ c * W ω := (mul_pos hc hω).le
    change ‖limitFunction v (c * W ω)‖ ≤ c * W ω
    rw [Real.norm_eq_abs, abs_of_nonneg (limitFunction_nonneg hv0.le hpos)]
    exact (limitFunction_bounds hv0.le hpos).2)
  refine lt_of_le_of_ne (variance_nonneg _ _) ?_
  intro hz
  have he := ae_eq_integral_of_variance_eq_zero hY hz.symm
  have hn : ∀ᵐ ω ∂μ, Y ω ≠ (∫ ω, Y ω ∂μ) := ae_iff.mpr (by
    simpa only [ne_eq, not_not] using hAtom _)
  have hf : ∀ᵐ ω ∂μ, False := by filter_upwards [he, hn] with ω a b using b a
  have hμ : μ = 0 := by simpa using hf
  have univMass : μ univ = 1 := measure_univ
  rw [hμ] at univMass
  simp at univMass

end Domains.Biology.Biochemistry.PCRObservabilityThreshold
