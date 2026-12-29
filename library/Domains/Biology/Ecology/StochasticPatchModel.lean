/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Patch models with stochastic dispersal: the metapopulation growth rate

A population lives in `n` patches. In the deterministic model the abundances `N i` at the next
time step are `N' i = ∑_j d i j · f j (N j) · N j` (`patchStep`): the fraction `d i j` of the
offspring of patch `j` goes to patch `i`, and `f j` is the per-capita growth function of patch `j`.
In the stochastic model the dispersal matrix and the growth functions depend on a random
environment `ξ t`, i.i.d. in time (`envStep`, `patchTraj`). Linearising at `0` gives the products of
the random matrices `D(ξ t) Λ(0, ξ t)` (`linTraj`) whose growth rate `M` is the *metapopulation
growth rate* (`HasGrowthRate`).

## Main definitions

* `spectralRadiusReal`, `matNorm`: the spectral radius of a real matrix and the entrywise `ℓ¹`
  norm (primitive matrices are Mathlib's `Matrix.IsPrimitive`).
* `patchStep`, `IsPatchGrowth`: the deterministic model and the hypotheses of Theorem 2.1 on the
  growth functions; `bhGrowth`, `hassellGrowth`: the Beverton–Holt and Hassell responses.
* `PatchEnv`, `envStep`, `patchTraj`, `linTraj`, `HasGrowthRate`: the random environment
  `(r, κ, d)` of the Beverton–Holt and Hassell models, the random dynamics, its linearisation at
  `0` and the metapopulation growth rate.
* `IsBHEnvironment`, `IsHassellEnvironment`: Assumption 2.3 and Assumption 2.4 on the environment.
* `averageEnv`, `uniformDispersal`: the averaged parameters and the dispersal matrix
  `(1 - η) I + η U_n` with a fraction `η` of the population dispersing uniformly.

## References

* A. Hening and S. Sabharwal, *Population size in stochastic multi-patch ecological models*,
  Journal of Mathematical Biology 92 (2026), 43, <https://doi.org/10.1007/s00285-026-02365-7>;
  open copy arXiv:2511.19743v1, whose numbering is used: Section 2 (Theorem 2.1, Assumptions 2.1 to
  2.4, Theorems 2.2 to 2.4, the subsection on slow and fast dispersal) and Appendices B and C.
* M. Benaïm and S. J. Schreiber, *Persistence of structured populations in random environments*,
  Theoretical Population Biology 76 (2009), 19–34.
-/

@[expose] public section

namespace Domains.Biology.Ecology.StochasticPatchModel

open MeasureTheory ProbabilityTheory Filter Topology

variable {n : ℕ}

/-- The **spectral radius** of a real matrix, the largest modulus of its complex eigenvalues, as a
real number. -/
noncomputable def spectralRadiusReal (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (M.map ((↑) : ℝ → ℂ))).toReal

/-- The entrywise `ℓ¹` **norm** `∑_{i j} |A i j|` of a matrix (any norm gives an equivalent
condition `E |ln ‖A‖| < ∞`). -/
def matNorm (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

/-- The **deterministic patch model**: `N' i = ∑_j d i j · f j (N j) · N j`, that is
`N' = D Λ(N) N` with `Λ(N) = diag (f j (N j))`.

Source: Hening–Sabharwal (2026), Section 2.1, model (1). -/
def patchStep (D : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ → ℝ) (N : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, D i j * (f j (N j) * N j)

/-- The **hypotheses of Theorem 2.1** on the per-capita growth function `g` of a patch: `g` is
strictly positive, continuous and strictly decreasing on `[0, ∞)`, has a limit `< 1` at `∞`, and
`x ↦ x g x` is strictly increasing on `[0, ∞)` ("decreasing" and "increasing" are read as strict,
as the Beverton–Holt and Hassell responses are).

Source: Hening–Sabharwal (2026), Theorem 2.1. -/
structure IsPatchGrowth (g : ℝ → ℝ) : Prop where
  /-- `g` is strictly positive on `[0, ∞)`. -/
  pos : ∀ x, 0 ≤ x → 0 < g x
  /-- `g` is continuous on `[0, ∞)`. -/
  continuousOn : ContinuousOn g (Set.Ici 0)
  /-- `g` is strictly decreasing on `[0, ∞)`. -/
  strictAnti : StrictAntiOn g (Set.Ici 0)
  /-- The limit of `g` at `∞` is below `1`. -/
  limit_lt_one : ∃ L : ℝ, L < 1 ∧ Tendsto g atTop (𝓝 L)
  /-- `x ↦ x g x` is strictly increasing on `[0, ∞)`. -/
  strictMono_mul : StrictMonoOn (fun x => x * g x) (Set.Ici 0)

/-- The **Beverton–Holt response** `r / (1 + κ x)`.

Source: Hening–Sabharwal (2026), Remark 2.1. -/
noncomputable def bhGrowth (r κ : ℝ) (x : ℝ) : ℝ :=
  r / (1 + κ * x)

/-- The **Hassell response** `α / (1 + K x) ^ c`.

Source: Hening–Sabharwal (2026), Remark 2.1. -/
noncomputable def hassellGrowth (c α K : ℝ) (x : ℝ) : ℝ :=
  α / (1 + K * x) ^ c

/-- The **random environment** of the Beverton–Holt and Hassell models: the growth rates
`r i` (or `α i`), the competition rates `κ i` (or `K i`) and the dispersal matrix `d`. -/
abbrev PatchEnv (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ)

/-- The **fitness functions** of the Beverton–Holt model in the environment `e = (r, κ, d)`:
`r j / (1 + κ j x)`. -/
noncomputable def bhFitness (e : PatchEnv n) (j : Fin n) (x : ℝ) : ℝ :=
  bhGrowth (e.1 j) (e.2.1 j) x

/-- The **fitness functions** of the Hassell model with the exponent `c` in the environment
`e = (α, K, d)`: `α j / (1 + K j x) ^ c`. -/
noncomputable def hassellFitness (c : ℝ) (e : PatchEnv n) (j : Fin n) (x : ℝ) : ℝ :=
  hassellGrowth c (e.1 j) (e.2.1 j) x

/-- One **random step** `N' = D(e) Λ(N, e) N` of the patch model in the environment `e`, for the
fitness functions `fit` and the dispersal matrix `disp e`.

Source: Hening–Sabharwal (2026), Section 2.2, model (3). -/
def envStep (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (e : PatchEnv n) (N : Fin n → ℝ) : Fin n → ℝ :=
  patchStep (disp e) (fit e) N

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The **random dynamics**: `N 0 = N₀` and `N (t + 1) = envStep (ξ t ω) (N t)`.

Source: Hening–Sabharwal (2026), Section 2.2, model (3). -/
def patchTraj (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → PatchEnv n) (N₀ : Fin n → ℝ) (ω : Ω) : ℕ → Fin n → ℝ
  | 0 => N₀
  | t + 1 => envStep fit disp (ξ t ω) (patchTraj fit disp ξ N₀ ω t)

/-- The **linearisation at `0`** of one step, `Ñ' = D(e) Λ(0, e) Ñ`. -/
def linStep (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (e : PatchEnv n) (Ñ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ j, disp e i j * (fit e j 0 * Ñ j)

/-- The **linearised dynamics** `Ñ (t + 1) = D(ξ t) Λ(0, ξ t) Ñ t`, the product of the random
matrices applied to `Ñ₀`. -/
def linTraj (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (ξ : ℕ → Ω → PatchEnv n) (Ñ₀ : Fin n → ℝ) (ω : Ω) : ℕ → Fin n → ℝ
  | 0 => Ñ₀
  | t + 1 => linStep fit disp (ξ t ω) (linTraj fit disp ξ Ñ₀ ω t)

/-- `M` is the **metapopulation growth rate** from the initial vector `Ñ₀` (`M ∈ [-∞, ∞)`):
almost surely `(1 / t) ln (Ñ₁ (t) + ⋯ + Ñ_n (t)) → M` for the linearised dynamics.

Source: Hening–Sabharwal (2026), Section 2.2 (Assumption 2.1 and the sentence after it). -/
def HasGrowthRate (fit : PatchEnv n → Fin n → ℝ → ℝ) (disp : PatchEnv n → Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) (Ñ₀ : Fin n → ℝ) (M : EReal) : Prop :=
  ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ =>
    (((t : ℝ)⁻¹ * Real.log (∑ i, linTraj fit disp ξ Ñ₀ ω t i) : ℝ) : EReal)) atTop (𝓝 M)

/-- The environment is an **i.i.d. sequence** of random variables in `PatchEnv n`. -/
def IsIID (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) : Prop :=
  (∀ t, Measurable (ξ t)) ∧ iIndepFun ξ μ ∧ ∀ t, IdentDistrib (ξ t) (ξ 0) μ μ

/-- The **dispersal matrix** of the environment `e = (r, κ, d)`. -/
def dispersal (e : PatchEnv n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of e.2.2

/-- **Assumption 2.3** on the environment of the Beverton–Holt model: `(ξ t)` is i.i.d.,
`E ln⁺ (max_j r_j / κ_j + max_j r_j + 2 max_j r_j κ_j) < ∞`, and almost surely `r i > 0`,
`κ i > 0`, `0 < d i j < 1` and `∑_j d i j = 1` (row sums `1`, as the source prints; its model (1)
and its appendix proofs use column sums `1`, with `d i j` the fraction moving from `j` to `i`).
The environment assumptions are unsatisfiable for one patch (`n = 1`: `0 < d < 1` and `d = 1`).

Source: Hening–Sabharwal (2026), Assumption 2.3. -/
structure IsBHEnvironment [NeZero n] (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) : Prop where
  /-- The environment is i.i.d. -/
  iid : IsIID μ ξ
  /-- The logarithmic moment of the bound on the population. -/
  moment : Integrable (fun ω => max (Real.log
    ((Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j / (ξ 0 ω).2.1 j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j) +
      2 * (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j * (ξ 0 ω).2.1 j))) 0) μ
  /-- Almost surely the parameters are positive and the dispersal matrix has positive entries
  below `1` and row sums `1`. -/
  ae : ∀ᵐ ω ∂μ, (∀ i, 0 < (ξ 0 ω).1 i) ∧ (∀ i, 0 < (ξ 0 ω).2.1 i) ∧
    (∀ i j, 0 < (ξ 0 ω).2.2 i j ∧ (ξ 0 ω).2.2 i j < 1) ∧ ∀ i, ∑ j, (ξ 0 ω).2.2 i j = 1

/-- **Assumption 2.4** on the environment of the Hassell model with the exponent `c`: `c ∈ (0, 1)`,
`(ξ t)` is i.i.d., `E ln⁺ (max_j α_j / K_j ^ c + max_j α_j + max_j α_j K_j ^ 2) < ∞`, and almost
surely `α i > 0`, `K i > 0`, `0 < d i j < 1` and `∑_j d i j = 1` (row sums `1`, as in
`IsBHEnvironment`; unsatisfiable for one patch).

Source: Hening–Sabharwal (2026), Assumption 2.4. -/
structure IsHassellEnvironment [NeZero n] (c : ℝ) (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) :
    Prop where
  /-- The exponent is in `(0, 1)`. -/
  exponent : 0 < c ∧ c < 1
  /-- The environment is i.i.d. -/
  iid : IsIID μ ξ
  /-- The logarithmic moment of the bound on the population. -/
  moment : Integrable (fun ω => max (Real.log
    ((Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j / (ξ 0 ω).2.1 j ^ c) +
      (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j) +
      (Finset.univ.sup' Finset.univ_nonempty fun j => (ξ 0 ω).1 j * (ξ 0 ω).2.1 j ^ 2))) 0) μ
  /-- Almost surely the parameters are positive and the dispersal matrix has positive entries
  below `1` and row sums `1`. -/
  ae : ∀ᵐ ω ∂μ, (∀ i, 0 < (ξ 0 ω).1 i) ∧ (∀ i, 0 < (ξ 0 ω).2.1 i) ∧
    (∀ i j, 0 < (ξ 0 ω).2.2 i j ∧ (ξ 0 ω).2.2 i j < 1) ∧ ∀ i, ∑ j, (ξ 0 ω).2.2 i j = 1

/-- The **averaged environment** `(E r, E κ, E d)` of the environment `ξ`: the means of the
parameters (the Bochner integral, `0` if a parameter is not integrable). -/
noncomputable def averageEnv (μ : Measure Ω) (ξ : ℕ → Ω → PatchEnv n) : PatchEnv n :=
  (fun i => ∫ ω, (ξ 0 ω).1 i ∂μ, fun i => ∫ ω, (ξ 0 ω).2.1 i ∂μ,
    fun i j => ∫ ω, (ξ 0 ω).2.2 i j ∂μ)

/-- The **dispersal matrix** `(1 - η) I + η U_n` in which a fraction `η` of the population
disperses and the dispersed individuals are equally likely to go to each of the `n` patches
(`U_n` has all entries `1 / n`).

Source: Hening–Sabharwal (2026), Section 2.4. -/
noncomputable def uniformDispersal (n : ℕ) (η : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (1 - η) * (if i = j then 1 else 0) + η * (n : ℝ)⁻¹

/-- The **Beverton–Holt dispersal** of the environment of the slow and fast dispersal subsection:
the dispersal matrix `uniformDispersal n η`, independent of the environment. -/
noncomputable def uniformDisp (η : ℝ) : PatchEnv n → Matrix (Fin n) (Fin n) ℝ :=
  fun _ => uniformDispersal n η


/-- **The Beverton–Holt response satisfies the hypotheses of Theorem 2.1:** `r / (1 + κ x)` with
`r > 0` and `κ > 0` is `IsPatchGrowth`.

Source: Hening–Sabharwal (2026), Remark 2.1 (derived here). -/
theorem bhGrowth_isPatchGrowth (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ) :
    IsPatchGrowth (bhGrowth r κ) where
  pos x hx := by
    unfold bhGrowth
    have : 0 ≤ x := hx
    positivity
  continuousOn := by
    unfold bhGrowth
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun x hx => ?_
    have : 0 ≤ x := hx
    positivity
  strictAnti a ha b hb hab := by
    have ha' : 0 ≤ a := ha
    unfold bhGrowth
    exact div_lt_div_of_pos_left hr (by positivity) (by nlinarith)
  limit_lt_one := by
    refine ⟨0, zero_lt_one, ?_⟩
    unfold bhGrowth
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
      (tendsto_id.const_mul_atTop hκ))
  strictMono_mul a ha b hb hab := by
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    unfold bhGrowth
    simp only
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hr hκ, mul_nonneg ha' hb']

/-- **The Hassell response satisfies the hypotheses of Theorem 2.1:** `α / (1 + K x) ^ c` with
`α > 0`, `K > 0` and `0 < c < 1` is `IsPatchGrowth`.

Source: Hening–Sabharwal (2026), Remark 2.1 (derived here). -/
theorem hassellGrowth_isPatchGrowth (c α K : ℝ) (hc : 0 < c ∧ c < 1) (hα : 0 < α) (hK : 0 < K) :
    IsPatchGrowth (hassellGrowth c α K) where
  pos x hx := by
    unfold hassellGrowth
    have : 0 ≤ x := hx
    have : 0 < (1 + K * x) ^ c := Real.rpow_pos_of_pos (by positivity) c
    positivity
  continuousOn := by
    unfold hassellGrowth
    refine continuousOn_const.div ((continuousOn_const.add (continuousOn_const.mul
      continuousOn_id)).rpow_const fun x hx => Or.inl ?_) fun x hx => ?_
    · have : 0 ≤ x := hx
      change 1 + K * x ≠ 0
      positivity
    · have : 0 ≤ x := hx
      change (1 + K * x) ^ c ≠ 0
      exact (Real.rpow_pos_of_pos (by positivity) c).ne'
  strictAnti a ha b hb hab := by
    have ha' : 0 ≤ a := ha
    unfold hassellGrowth
    have h1 : (1 + K * a) ^ c < (1 + K * b) ^ c :=
      Real.rpow_lt_rpow (by positivity) (by nlinarith) hc.1
    exact div_lt_div_of_pos_left hα (Real.rpow_pos_of_pos (by positivity) c) h1
  limit_lt_one := by
    refine ⟨0, zero_lt_one, ?_⟩
    unfold hassellGrowth
    exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hc.1).comp
      (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hK)))
  strictMono_mul a ha b hb hab := by
    have ha' : 0 ≤ a := ha
    have hb' : 0 ≤ b := hb
    unfold hassellGrowth
    simp only
    have hA : 0 < (1 + K * a) ^ c := Real.rpow_pos_of_pos (by positivity) c
    have hB : 0 < (1 + K * b) ^ c := Real.rpow_pos_of_pos (by positivity) c
    rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hA hB]
    have key : a * (1 + K * b) ^ c < b * (1 + K * a) ^ c := by
      rcases ha'.eq_or_lt with h0 | hpos
      · subst h0
        simp only [zero_mul, mul_zero, add_zero, Real.one_rpow, mul_one]
        linarith
      · have hu : (1 + K * b) / (1 + K * a) < b / a := by
          rw [div_lt_div_iff₀ (by positivity) hpos]
          nlinarith [mul_pos hK hpos]
        have hv : 1 < b / a := (one_lt_div hpos).mpr hab
        have h1 : ((1 + K * b) / (1 + K * a)) ^ c < (b / a) ^ c :=
          Real.rpow_lt_rpow (by positivity) hu hc.1
        have h2 : (b / a) ^ c < b / a := by
          have := Real.rpow_lt_rpow_of_exponent_lt hv hc.2
          simpa using this
        have h3 : ((1 + K * b) / (1 + K * a)) ^ c < b / a := h1.trans h2
        rw [Real.div_rpow (by positivity) (by positivity), div_lt_div_iff₀ hA hpos] at h3
        linarith
    nlinarith [mul_pos hα hA, mul_pos hα hB, mul_lt_mul_of_pos_left key hα]

end Domains.Biology.Ecology.StochasticPatchModel
