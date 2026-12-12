/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ThinningImmigration
public import MathlibExt.Probability.Distributions.PoissonKernel
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Counts in a cell lineage with replication and division

The count transition uses the binomial survivors and independent Poisson immigrants of each
constant-rate immigration–death phase. Replication switches the rate and division samples a
daughter by binomial thinning. Stationarity is imposed on a probability *measure*, not on a
parameter or a family already assumed to be Poisson.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal unitInterval ProbabilityTheory

namespace SystemsBiology

/-- A cell cycle with transcription rate `λ ≥ 0` per copy, independent per-mRNA degradation rate
`σ > 0`, replication at `R`, and division at `D`, where `0 < R < D`. The rates and times are
nonnegative real numbers. There is one copy before replication and two afterwards.

Sources: Cloez et al., *Probabilistic and Piecewise Deterministic models in Biology*, §4.1,
https://doi.org/10.1051/proc/201760225. -/
structure ReplicatingCellCycle where
  /-- Transcription events per unit time for each copy, nonnegative.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  transcription : ℝ≥0
  /-- Per-mRNA degradation rate, measured per unit time.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  degradation : ℝ≥0
  /-- Degradation is strictly positive, so its reciprocal is the mean lifetime.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  degradation_pos : 0 < degradation
  /-- Deterministic time since birth when the gene is replicated.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  replication : ℝ≥0
  /-- Deterministic time from birth to the next division.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  division : ℝ≥0
  /-- The replication event is strictly after birth.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  replication_pos : 0 < replication
  /-- The replication event is strictly before division.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
  replication_lt_division : replication < division

namespace ReplicatingCellCycle

/-- Single-molecule survival probability `exp(-tσ)` for nonnegative elapsed time `t` and the
positive degradation rate `σ` of the cycle.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225. -/
noncomputable def survival (c : ReplicatingCellCycle) (t : ℝ≥0) : I :=
  ⟨exp (-(t * c.degradation : ℝ)), (exp_pos _).le,
    exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))⟩

/-- Mean number `(k/σ)(1-exp(-tσ))` of surviving immigrants from constant-rate transcription
at `k ≥ 0` over `t ≥ 0` with independent degradation of rate `σ > 0`.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225; constant-rate transition. -/
noncomputable def recruits (c : ReplicatingCellCycle) (k t : ℝ≥0) : ℝ≥0 :=
  k / c.degradation * (unitInterval.toNNReal (unitInterval.symm (survival c t)))

/-- The constant-rate mRNA transition from a count measure `μ`, for duration `t ≥ 0`,
transcription `k ≥ 0` and degradation `σ > 0`: independently thin by `exp(-tσ)` and add an
independent Poisson count of mean `(k/σ)(1-exp(-tσ))`.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225; constant-rate transition. -/
noncomputable def phase (c : ReplicatingCellCycle) (k t : ℝ≥0) (μ : Measure ℕ) :=
  thinPoissonImmigration (survival c t) (recruits c k t) μ

/-- From any birth count law `μ`, first run an immigration–death transition at transcription rate
`λ` for `min(s,R)`, then at rate `2λ` for `(s-R)₊`. In a phase of duration `t ≥ 0` at rate `k`,
old mRNAs survive independently with probability `exp(-σt)`, and the independent new survivors
are Poisson of mean `(k/σ)(1-exp(-σt))`. Here `λ ≥ 0`, `σ > 0`, `0 < R < D`; an age `s = D`
denotes the instant just before division. The definition extends to all nonnegative `s` without
inserting a division.

Sources: Cloez et al., §4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
noncomputable def mrnaLaw (c : ReplicatingCellCycle) (s : ℝ≥0) (μ : Measure ℕ) : Measure ℕ :=
  phase c (2 * c.transcription) (s - c.replication)
    (phase c c.transcription (min s c.replication) μ)

local notation "halfRetention" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- The newborn-to-newborn count transition: after the two transcription phases of a cycle
(`λ ≥ 0`, `σ > 0`, `0 < R < D`), independently retain each predivision mRNA with probability
one half in the followed daughter. The input `μ` is the birth count measure.

Sources: Cloez et al., §4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
noncomputable def daughterLaw (c : ReplicatingCellCycle) (μ : Measure ℕ) : Measure ℕ :=
  binomialThinning halfRetention (c.mrnaLaw c.division μ)

private noncomputable def arrivals (c : ReplicatingCellCycle) (s : ℝ≥0) : ℝ≥0 :=
  recruits c c.transcription s + recruits c c.transcription (s - c.replication)

private theorem survival_split (c : ReplicatingCellCycle) (s : ℝ≥0) :
    survival c (s - c.replication) * survival c (min s c.replication) = survival c s := by
  apply Subtype.ext
  change exp (-((↑(s - c.replication) : ℝ) * c.degradation)) *
    exp (-((↑(min s c.replication) : ℝ) * c.degradation)) = exp (-(s * c.degradation : ℝ))
  rw [← exp_add]
  congr 1
  rcases le_total s c.replication with h | h
  · simp [min_eq_left h, tsub_eq_zero_of_le h]
  · rw [min_eq_right h, NNReal.coe_sub h]
    ring

private theorem law_eq (c : ReplicatingCellCycle) (s : ℝ≥0) (μ : Measure ℕ)
    [IsProbabilityMeasure μ] :
    c.mrnaLaw s μ = thinPoissonImmigration (survival c s) (arrivals c s) μ := by
  rw [mrnaLaw, phase, phase, thinPoissonImmigration_comp, survival_split]
  congr 1
  apply NNReal.eq
  have he := congrArg ((↑) : I → ℝ) (survival_split c s)
  change (survival c (s - c.replication) : ℝ) * (survival c (min s c.replication) : ℝ) =
    (survival c s : ℝ) at he
  simp only [arrivals, recruits, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_ofNat, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  rw [← he]
  ring

private theorem daughter_eq (c : ReplicatingCellCycle) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    c.daughterLaw μ = thinPoissonImmigration (halfRetention * survival c c.division)
      (unitInterval.toNNReal halfRetention * arrivals c c.division) μ := by
  rw [daughterLaw, law_eq, ← add_zero (unitInterval.toNNReal halfRetention * _),
    ← thinPoissonImmigration_comp]
  unfold thinPoissonImmigration
  rw [poissonMeasure_zero]
  unfold binomialThinning
  simp

/-- For any newborn count probability law `μ`, at `0 ≤ u ≤ 1` the daughter's generating
function at `1-u` is the mother's birth generating function at `1-e^(-Dσ)u/2` times
`exp(-(λ/(2σ))(2-e^(-Dσ)-e^(-(D-R)σ))u)`. The transcription rate `λ` is nonnegative,
`σ > 0`, `0 < R < D`, and each predivision molecule is retained independently with probability
one half. No newborn moment or equilibrium assumption is needed.

Sources: derived here from the two transcription phases and binomial division in Cloez et al.,
§4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
theorem pgf_daughterLaw (c : ReplicatingCellCycle) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    MathlibExt.Probability.pgf id (c.daughterLaw μ) (1 - u) =
      MathlibExt.Probability.pgf id μ (1 - exp (-(c.division * c.degradation : ℝ)) * u / 2) *
        exp (-(c.transcription / (2 * c.degradation : ℝ) *
          (2 - exp (-(c.division * c.degradation : ℝ)) -
            exp (-(((c.division : ℝ) - c.replication) * c.degradation))) * u)) := by
  rw [daughter_eq, pgf_thinPoissonImmigration _ _ _ hu]
  simp only [arrivals, recruits, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div,
    unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  change MathlibExt.Probability.pgf id μ (1 - 1 / 2 * exp _ * u) *
    exp (-(1 / 2 * (_ * (1 - exp _) + _ * (1 - exp _)) * u)) = _
  rw [NNReal.coe_sub c.replication_lt_division.le]
  congr 2 <;> ring

private noncomputable def newborn (c : ReplicatingCellCycle) : ℝ≥0 :=
  arrivals c c.division / (2 - (unitInterval.toNNReal (survival c c.division)))

private theorem coe_newborn (c : ReplicatingCellCycle) : (newborn c : ℝ) =
    (arrivals c c.division : ℝ) / (2 - (survival c c.division : ℝ)) := by
  have hp : (unitInterval.toNNReal (survival c c.division)) ≤ 2 := by
    change ((survival c c.division : I) : ℝ) ≤ (2 : ℝ)
    linarith [(survival c c.division).2.2]
  rw [newborn, NNReal.coe_div, NNReal.coe_sub hp, NNReal.coe_ofNat, unitInterval.coe_toNNReal]

private theorem newborn_fixed (c : ReplicatingCellCycle) (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    c.daughterLaw μ = μ ↔ μ = poissonMeasure (newborn c) := by
  rw [daughter_eq]
  apply thinPoissonImmigration_fixed_iff
  · change 1 / 2 * (survival c c.division : ℝ) < 1
    linarith [(survival c c.division).2.2]
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, unitInterval.coe_toNNReal,
      unitInterval.coe_toNNReal, coe_newborn]
    change 1 / 2 * (survival c c.division : ℝ) * _ + 1 / 2 * _ = _
    have h : 0 < 2 - (survival c c.division : ℝ) := by linarith [(survival c c.division).2.2]
    field_simp
    ring

/-- The real-valued equilibrium mRNA mean at nonnegative age `s`, with per-copy rate `λ ≥ 0`,
degradation `σ > 0` and times `0 < R < D`: `(λ/σ)(1-exp(-(s+D-R)σ)/(2-exp(-Dσ))`
`+ 𝟙{s≥R}(1-exp(-(s-R)σ)))`. It is used up to the predivision endpoint `D`.

Sources: Cloez et al., §4.1, Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
noncomputable def mrnaMean (c : ReplicatingCellCycle) (s : ℝ≥0) : ℝ :=
  (c.transcription : ℝ) / c.degradation *
    (1 - exp (-(((s : ℝ) + c.division - c.replication) * c.degradation)) /
      (2 - exp (-((c.division : ℝ) * c.degradation))) +
      if c.replication ≤ s then 1 - exp (-(((s : ℝ) - c.replication) * c.degradation)) else 0)

private theorem parameter_eq (c : ReplicatingCellCycle) (s : ℝ≥0) :
    (((unitInterval.toNNReal (survival c s)) * newborn c + arrivals c s : ℝ≥0) : ℝ) =
      c.mrnaMean s := by
  have he (t : ℝ≥0) : (survival c t : ℝ) = exp (-((t : ℝ) * c.degradation)) := rfl
  have hd := c.replication_lt_division.le
  have hv : exp (-(((s : ℝ) + c.division - c.replication) * c.degradation)) =
      exp (-((s : ℝ) * c.degradation)) *
        exp (-(((c.division : ℝ) - c.replication) * c.degradation)) := by
    rw [← exp_add]; congr 1; ring
  have den : 0 < 2 - exp (-((c.division : ℝ) * c.degradation)) := by
    rw [← he]; linarith [(survival c c.division).2.2]
  simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal, coe_newborn, arrivals,
    recruits, NNReal.coe_div, unitInterval.coe_symm_eq, mrnaMean, he, NNReal.coe_sub hd, hv]
  have alg (b u v w z : ℝ) (h : 2 - v ≠ 0) :
      u * ((b * (1 - v) + b * (1 - w)) / (2 - v)) + (b * (1 - u) + b * (1 - z)) =
        b * (1 - u * w / (2 - v) + (1 - z)) := by
    field_simp
    ring
  by_cases h : c.replication ≤ s
  · rw [ite_eq_left h, NNReal.coe_sub h]
    exact alg _ _ _ _ _ den.ne'
  · simp only [ite_eq_right h, tsub_eq_zero_of_le (le_of_not_ge h), NNReal.coe_zero, zero_mul,
      neg_zero, exp_zero]
    simpa only [sub_self, mul_zero, add_zero] using alg _ _ _ _ 1 den.ne'

/-- **Poisson mRNA number across the cell cycle.** For per-copy transcription `λ ≥ 0`,
independent degradation `σ > 0` and `0 < R < D`, there exists a unique invariant newborn count
probability law. For *any* birth probability law `μ` invariant under fair binomial partition at
`D`, the count law at every `0 ≤ s < D` is Poisson with the parameter in Proposition 4.1.
The parameter is nonnegative and is the actual expectation of the count.

Sources: Cloez et al., *Probabilistic and Piecewise Deterministic models in Biology*, §4.1,
Proposition 4.1, https://doi.org/10.1051/proc/201760225. -/
theorem equilibrium_mrna (c : ReplicatingCellCycle) :
    (∃! ν : Measure ℕ, IsProbabilityMeasure ν ∧ c.daughterLaw ν = ν) ∧
    ∀ (μ : Measure ℕ) [IsProbabilityMeasure μ], c.daughterLaw μ = μ →
      ∀ s : Ico (0 : ℝ≥0) c.division, 0 ≤ c.mrnaMean s ∧
        c.mrnaLaw s μ = poissonMeasure (c.mrnaMean s).toNNReal ∧
        (∫ n, (n : ℝ) ∂c.mrnaLaw s μ) = c.mrnaMean s := by
  constructor
  · refine ⟨poissonMeasure (newborn c), ⟨inferInstance, (newborn_fixed c _).2 rfl⟩, ?_⟩
    rintro ν ⟨hν, hfix⟩
    exact (newborn_fixed c ν).1 hfix
  · intro μ _ hμ s
    rw [(newborn_fixed c μ).1 hμ, law_eq, thinPoissonImmigration_poissonMeasure]
    have hp := parameter_eq c s
    have hn : 0 ≤ c.mrnaMean s := hp ▸ NNReal.coe_nonneg _
    have he := congrArg Real.toNNReal hp
    rw [Real.toNNReal_coe] at he
    rw [he, integral_natCast_poissonMeasure, Real.toNNReal_of_nonneg hn]
    exact ⟨hn, rfl, rfl⟩

/-- Every invariant newborn probability law is Poisson with the nonnegative age-zero mean of
Proposition 4.1. The cell has per-copy transcription `λ ≥ 0`, independent degradation `σ > 0`,
replicates at `0 < R < D` and independently assigns each predivision mRNA to the followed
daughter with probability one half, as in `daughterLaw`. Invariance does not assume any
moment bound on the newborn count.

Sources: Cloez et al., §4.1, Proposition 4.1, arXiv:1706.09163v1. -/
theorem invariant_birth_mrna (c : ReplicatingCellCycle) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : c.daughterLaw μ = μ) : 0 ≤ c.mrnaMean 0 ∧ μ = poissonMeasure (c.mrnaMean 0).toNNReal := by
  have h := parameter_eq c 0
  have hz : (newborn c : ℝ) = c.mrnaMean 0 := by
    simpa [survival, arrivals, recruits, unitInterval.coe_symm_eq] using h
  rw [← hz, Real.toNNReal_coe]
  exact ⟨(newborn c).2, (newborn_fixed c μ).1 hμ⟩

private theorem mean_before (c : ReplicatingCellCycle) {t : ℝ} (ht : 0 ≤ t)
    (htR : t < c.replication) : c.mrnaMean t.toNNReal =
      c.transcription / (c.degradation : ℝ) +
        (c.mrnaMean 0 - c.transcription / (c.degradation : ℝ)) * exp (-(t * c.degradation)) := by
  have ht' : t.toNNReal < c.replication := by
    change (t.toNNReal : ℝ) < (c.replication : ℝ)
    rwa [Real.coe_toNNReal t ht]
  have he : exp (-((t + c.division - c.replication) * c.degradation)) =
      exp (-(((c.division : ℝ) - c.replication) * c.degradation)) * exp (-(t * c.degradation)) := by
    rw [← exp_add]; congr 1; ring
  simp only [mrnaMean, ite_eq_right ht'.not_ge, ite_eq_right c.replication_pos.not_ge,
    NNReal.coe_zero,
    zero_add, Real.coe_toNNReal _ ht, he, add_zero]
  ring

private theorem same_increment {f g f' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hf : ∀ t ∈ Icc 0 s, HasDerivWithinAt f (f' t) (Icc 0 s) t)
    (hg : ∀ t ∈ Icc 0 s, HasDerivWithinAt g (f' t) (Icc 0 s) t) :
    f s - f 0 = g s - g 0 := by
  have hh (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivWithinAt (fun t => f t - g t) 0 (Icc 0 s) t := by
    exact ((hf t ht).sub (hg t ht)).congr_deriv (sub_self _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hh
    (fun t _ => (norm_zero : ‖(0 : ℝ)‖ = 0).le) s (right_mem_Icc.mpr hs)
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  linarith

private theorem protein_balances {k g b x₀ s : ℝ} (hg : 0 < g) (hs : 0 ≤ s)
    (p C V : ℝ → ℝ) :
    let q := fun t : ℝ => exp (-(t * g))
    let x := fun t : ℝ => b + (x₀ - b) * q t
    let d := fun t : ℝ => (1 - q t) / g
    (∀ t ∈ Icc 0 s, HasDerivWithinAt p (k * x t) (Icc 0 s) t) →
    (∀ t ∈ Icc 0 s, HasDerivWithinAt C (k * x t - g * C t) (Icc 0 s) t) →
    (∀ t ∈ Icc 0 s, HasDerivWithinAt V (k * x t + 2 * k * C t) (Icc 0 s) t) →
    p s = p 0 + k * (b * s + (x₀ - b) * d s) ∧
    V s = V 0 + k * (b * s + (x₀ - b) * d s) + 2 * k * (C 0 * d s +
      k * (b * (s - d s) / g + (x₀ - b) * (d s - s * q s) / g)) := by
  intro q x d hp hC hV
  have hq (t : ℝ) : HasDerivAt q (-g * q t) t := by
    convert (((hasDerivAt_id t).mul_const g).neg.exp) using 1 <;> simp [q]; ring
  have hd (t : ℝ) : HasDerivAt d (q t) t := by
    refine (((hq t).const_sub 1).div_const g).congr_deriv ?_
    field_simp
  let A (t : ℝ) := k * (b * t + (x₀ - b) * d t)
  have hA (t : ℝ) : HasDerivAt A (k * x t) t := by
    refine ((((hasDerivAt_id t).const_mul b).add
      ((hd t).const_mul (x₀ - b))).const_mul k).congr_deriv ?_
    simp [x]
  let B (t : ℝ) := C 0 * q t + k * (b * d t + (x₀ - b) * (t * q t))
  have hB (t : ℝ) : HasDerivAt B (k * x t - g * B t) t := by
    refine (((hq t).const_mul (C 0)).add ((((hd t).const_mul b).add
      (((hasDerivAt_id t).mul (hq t)).const_mul (x₀ - b))).const_mul k)).congr_deriv ?_
    simp only [x, B, d, id_eq]
    field_simp; ring
  have heq (t : ℝ) (ht : t ∈ Icc 0 s) : C t = B t := by
    have hder (u : ℝ) (hu : u ∈ Icc 0 t) :
        HasDerivWithinAt (fun v => (C v - B v) / q v) 0 (Icc 0 t) u := by
      have hsub : Icc (0 : ℝ) t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
      refine ((((hC u (hsub hu)).mono hsub).sub (hB u).hasDerivWithinAt).div
        (hq u).hasDerivWithinAt (exp_ne_zero _)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    have hh := same_increment (g := fun _ => (0 : ℝ)) ht.1 hder
      (fun u _ => (hasDerivAt_const u (0 : ℝ)).hasDerivWithinAt)
    apply sub_eq_zero.mp
    simpa [B, q, d] using hh
  let H (t : ℝ) := A t + 2 * k * (C 0 * d t +
    k * (b * (t - d t) / g + (x₀ - b) * (d t - t * q t) / g))
  have hH (t : ℝ) : HasDerivAt H (k * x t + 2 * k * B t) t := by
    refine ((hA t).add ((((hd t).const_mul (C 0)).add
      ((((((hasDerivAt_id t).sub (hd t)).const_mul b).div_const g).add
        ((((hd t).sub ((hasDerivAt_id t).mul (hq t))).const_mul (x₀ - b)).div_const g)).const_mul k)
      ).const_mul (2 * k))).congr_deriv ?_
    simp only [B, d, id_eq]
    field_simp; ring
  have hm := same_increment hs hp (fun t _ => (hA t).hasDerivWithinAt)
  have hv := same_increment hs hV (fun t ht => by rw [heq t ht]; exact (hH t).hasDerivWithinAt)
  have hA0 : A 0 = 0 := by simp [A, d, q]
  have hH0 : H 0 = 0 := by simp [H, hA0, d, q]
  rw [hA0, sub_zero] at hm
  rw [hH0, sub_zero] at hv
  exact ⟨by change p s = p 0 + A s; linarith, by
    change V s = V 0 + A s + _
    dsimp only [H] at hv
    linarith⟩

/-- Before replication, the jump generator at counts `(m,p)` acts on an observable `f` by
summing its increments for transcription `(m+1,p)`, degradation `(m-1,p)` and translation
`(m,p+1)` with rates `λ`, `σm` and `km`. Here `λ,k ≥ 0`, `σ > 0`, no protein degrades, and at
`m=0` the degradation term is zero irrespective of truncated subtraction.

Sources: Cloez et al., §4.1, https://doi.org/10.1051/proc/201760225; generator derived here
from the three reaction rates. -/
noncomputable def translationGenerator (c : ReplicatingCellCycle) (k : ℝ≥0)
    (f : ℕ × ℕ → ℝ) (z : ℕ × ℕ) : ℝ :=
  c.transcription * (f (z.1 + 1, z.2) - f z) +
    c.degradation * (z.1 : ℝ) * (f (z.1 - 1, z.2) - f z) +
    k * (z.1 : ℝ) * (f (z.1, z.2 + 1) - f z)

-- Coordinate counts, cast to the reals for taking moments of the joint law.
local notation "Mᵣ" => (fun z : ℕ × ℕ => ((Prod.fst z : ℕ) : ℝ))
local notation "Pᵣ" => (fun z : ℕ × ℕ => ((Prod.snd z : ℕ) : ℝ))

/-- For any joint probability law with square-integrable coordinate counts `M,P`, the one-copy
reaction generator with rates `λ,σM,kM` has expectations `k E[M]` on `P`,
`λ E[P]-σ E[MP]+k E[M²]` on `MP`, and `k(2 E[MP]+E[M])` on `P²`.
Here `λ,k ≥ 0` and `σ > 0` are the transcription, translation and degradation rate constants.

Sources: derived from the three reactions of Cloez et al., §4.1, arXiv:1706.09163v1. -/
theorem translationGenerator_integrals (c : ReplicatingCellCycle) (k : ℝ≥0)
    (J : Measure (ℕ × ℕ)) [IsProbabilityMeasure J] (hM : MemLp Mᵣ 2 J) (hP : MemLp Pᵣ 2 J) :
    J[c.translationGenerator k Pᵣ] = (k : ℝ) * J[Mᵣ] ∧
    J[c.translationGenerator k (Mᵣ * Pᵣ)] = (c.transcription : ℝ) * J[Pᵣ] -
      c.degradation * J[Mᵣ * Pᵣ] + k * J[Mᵣ ^ 2] ∧
    J[c.translationGenerator k (Pᵣ ^ 2)] = (k : ℝ) * (2 * J[Mᵣ * Pᵣ] + J[Mᵣ]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hF : c.translationGenerator k Pᵣ = fun z => (k : ℝ) * Mᵣ z := by
      funext z; simp [translationGenerator]
    rw [hF, integral_const_mul]
  · have hF : c.translationGenerator k (Mᵣ * Pᵣ) = fun z =>
        c.transcription * Pᵣ z - c.degradation * (Mᵣ * Pᵣ) z + k * (Mᵣ ^ 2) z := by
      funext ⟨m, n⟩
      cases m <;> simp [translationGenerator]
      ring
    have h1 := (hP.integrable (by norm_num : (1 : ENNReal) ≤ 2)).const_mul (c.transcription : ℝ)
    have h2 := (hM.integrable_mul hP).const_mul (c.degradation : ℝ)
    have h3 := hM.integrable_sq.const_mul (k : ℝ)
    rw [hF]
    calc
      _ = _ + _ := integral_add (h1.sub h2) h3
      _ = _ := by simp only [Pi.sub_apply, integral_sub h1 h2, integral_const_mul, Pi.pow_apply]
  · have hF : c.translationGenerator k (Pᵣ ^ 2) = fun z =>
        k * (2 * (Mᵣ * Pᵣ) z + Mᵣ z) := by
      funext ⟨m, n⟩; simp [translationGenerator]; ring
    rw [hF, integral_const_mul, integral_add ((hM.integrable_mul hP).const_mul 2)
      (hM.integrable (by norm_num)), integral_const_mul]

/-- **Protein moments before replication.** Let `λ ≥ 0`, `σ > 0`, `0 < R < D`, and `0 ≤ s < R`.
Let the joint count laws on `[0,s]` have finite protein second moments and mRNA marginals given
by the cycle from an invariant birth probability law. Suppose their first protein moment, mixed
raw moment and second raw protein moment obey the jump-rate balances for translation at `k ≥ 0`,
no protein degradation, transcription at `λ` and degradation at `σ` (one-sided at endpoints).
Write `b = λ/σ`, `q = exp(-σs)`, `d = (1-q)/σ`, `x₀ = E[M₀]`, and `C₀ = Cov(M₀,P₀)`.
The protein mean increment is `k(bs+(x₀-b)d)`. The variance increment is this mean increment
plus `2k(C₀d+k[b(s-d)/σ+(x₀-b)(d-sq)/σ])`, hence affine in the birth moments.

Sources: Cloez et al., §4.1, Proposition 4.2, https://doi.org/10.1051/proc/201760225.
The two identities here are derived from the moment balances: the translation rate multiplies
both terms of the mean increment. The displayed variance coefficients are derived here. -/
theorem protein_moments_before_replication (c : ReplicatingCellCycle) (k : ℝ≥0) {s : ℝ}
    (hs : 0 ≤ s) (hsR : s < c.replication) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : c.daughterLaw μ = μ) (J : ℝ → Measure (ℕ × ℕ))
    (hprob : ∀ t ∈ Icc 0 s, IsProbabilityMeasure (J t))
    (hmarg : ∀ t ∈ Icc 0 s, (J t).map Prod.fst = c.mrnaLaw t.toNNReal μ)
    (h₂ : ∀ t ∈ Icc 0 s, MemLp Pᵣ 2 (J t))
    (hgen : ∀ f ∈ ({Pᵣ, Mᵣ * Pᵣ, Pᵣ ^ 2} : Set (ℕ × ℕ → ℝ)), ∀ t ∈ Icc 0 s,
      HasDerivWithinAt (fun u => (J u)[f]) ((J t)[c.translationGenerator k f]) (Icc 0 s) t) :
    let b := (c.transcription : ℝ) / c.degradation
    let q := exp (-(s * c.degradation))
    let d := (1 - q) / c.degradation
    let x₀ := c.mrnaMean 0
    let gain := (k : ℝ) * (b * s + (x₀ - b) * d)
    (J s)[Pᵣ] = (J 0)[Pᵣ] + gain ∧
      Var[Pᵣ; J s] = Var[Pᵣ; J 0] + gain + 2 * (k : ℝ) * (cov[Mᵣ, Pᵣ; J 0] * d +
        (k : ℝ) * (b * (s - d) / c.degradation + (x₀ - b) * (d - s * q) / c.degradation)) := by
  let b := (c.transcription : ℝ) / c.degradation
  let x (t : ℝ) := b + (c.mrnaMean 0 - b) * exp (-(t * c.degradation))
  let p (t : ℝ) := (J t)[Pᵣ]
  let C (t : ℝ) := (J t)[Mᵣ * Pᵣ] - x t * p t
  let V (t : ℝ) := (J t)[Pᵣ ^ 2] - (p t) ^ 2
  have hg : 0 < (c.degradation : ℝ) := by exact_mod_cast c.degradation_pos
  have laws (t : ℝ) (ht : t ∈ Icc 0 s) :
      0 ≤ x t ∧ (J t).map Prod.fst = poissonMeasure (x t).toNNReal := by
    have htR := ht.2.trans_lt hsR
    have htd : t.toNNReal < c.division := by
      change (t.toNNReal : ℝ) < (c.division : ℝ)
      rw [Real.coe_toNNReal _ ht.1]
      exact htR.trans (by exact_mod_cast c.replication_lt_division)
    have hh := (equilibrium_mrna c).2 μ hμ ⟨t.toNNReal, bot_le, htd⟩
    rw [hmarg t ht]
    rw [← show c.mrnaMean t.toNNReal = x t from mean_before c ht.1 htR]
    exact ⟨hh.1, hh.2.1⟩
  have moment (t : ℝ) (ht : t ∈ Icc 0 s) : (J t)[Mᵣ] = x t ∧
      (J t)[Mᵣ ^ 2] = x t + (x t) ^ 2 ∧ MemLp Mᵣ 2 (J t) := by
    let := hprob t ht
    obtain ⟨hx, hL⟩ := laws t ht
    have h1 : ∀ f : ℕ → ℝ, (∫ z, f z.1 ∂J t) = ∫ n, f n ∂poissonMeasure (x t).toNNReal := by
      intro f
      rw [← hL, integral_map measurable_fst.aemeasurable measurable_from_nat.aestronglyMeasurable]
    have hmem : MemLp (fun n : ℕ => (n : ℝ)) 2 ((J t).map Prod.fst) := by
      rw [hL]
      exact (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure _)
    refine ⟨(h1 fun n => (n : ℝ)).trans ?_, (h1 fun n => (n : ℝ) ^ 2).trans ?_,
      hmem.comp_of_map measurable_fst.aemeasurable⟩
    · rw [integral_natCast_poissonMeasure, Real.coe_toNNReal _ hx]
    · rw [integral_natCast_sq_poissonMeasure, Real.coe_toNNReal _ hx]
  have hgI (t : ℝ) (ht : t ∈ Icc 0 s) :=
    let := hprob t ht
    c.translationGenerator_integrals k (J t) (moment t ht).2.2 (h₂ t ht)
  have hp (t : ℝ) (ht : t ∈ Icc 0 s) :=
    (hgen Pᵣ (by simp) t ht).congr_deriv (hgI t ht).1
  have hmp (t : ℝ) (ht : t ∈ Icc 0 s) :=
    (hgen (Mᵣ * Pᵣ) (by simp) t ht).congr_deriv (hgI t ht).2.1
  have hpp (t : ℝ) (ht : t ∈ Icc 0 s) :=
    (hgen (Pᵣ ^ 2) (by simp) t ht).congr_deriv (hgI t ht).2.2
  have dx (t : ℝ) : HasDerivAt x (c.transcription - c.degradation * x t) t := by
    refine (((((hasDerivAt_id t).mul_const (c.degradation : ℝ)).neg.exp).const_mul
      (c.mrnaMean 0 - b)).const_add b).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, x, b]
    field_simp; ring
  have dp (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivWithinAt p ((k : ℝ) * x t) (Icc 0 s) t := by
    simpa only [p, (moment t ht).1] using hp t ht
  have dC (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivWithinAt C ((k : ℝ) * x t - c.degradation * C t) (Icc 0 s) t := by
    refine ((hmp t ht).sub ((dx t).hasDerivWithinAt.mul (dp t ht))).congr_deriv ?_
    rw [(moment t ht).2.1]
    dsimp only [C, p]
    ring
  have dV (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivWithinAt V ((k : ℝ) * x t + 2 * (k : ℝ) * C t) (Icc 0 s) t := by
    refine ((hpp t ht).sub ((dp t ht).pow 2)).congr_deriv ?_
    rw [(moment t ht).1]
    dsimp only [C, p]
    norm_num
    ring
  have HH := protein_balances (k := (k : ℝ)) (b := b) (x₀ := c.mrnaMean 0) hg hs p C V dp dC dV
  have h₀ : 0 ∈ Icc (0 : ℝ) s := left_mem_Icc.mpr hs
  have hₛ : s ∈ Icc (0 : ℝ) s := right_mem_Icc.mpr hs
  let := hprob 0 h₀
  let := hprob s hₛ
  have hcov : cov[Mᵣ, Pᵣ; J 0] = C 0 := by
    rw [covariance_eq_sub (moment 0 h₀).2.2 (h₂ 0 h₀), (moment 0 h₀).1]
  rw [variance_eq_sub (h₂ s hₛ), variance_eq_sub (h₂ 0 h₀), hcov]
  exact HH

end ReplicatingCellCycle
end SystemsBiology
