/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Domains.Biology.Dynamics.PlanarStability
import MathlibExt.Analysis.ODE.LyapunovStability
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-dose SVEIR measles model

The state space and parameters of the two-dose SVEIR model, admissible parameters, the
feasible region, the vector field, the disease-free state, the next-generation matrices and the
reproduction number, and the normalized sensitivity index. The disease-free threshold theorem
relates this spectral radius to the nonlinear dynamics on the closed feasible region. Below
threshold the linearization is Hurwitz. Above threshold, there are feasible initial states
arbitrarily close to the disease-free equilibrium whose trajectories leave a fixed neighborhood.

## References

* [M. A. Kuddus, M. Mohiuddin and A. Rahman, *Mathematical analysis of a measles transmission
  dynamics model in Bangladesh with double dose vaccination* (Eqs. (2)–(13), Results,
  Lemma 1, Tables 1–2 and Sensitivity analysis)][kuddus2021measles].
-/

namespace WantedExt.Biology.TwoDoseMeaslesThresholdWanted

open Filter Topology

@[expose] public section

/-- Coordinates `(S, V₁, V₂, E, I)`, with the sup norm. -/
abbrev State := Fin 5 → ℝ

/-- Parameters `N, μ, η, ρ, σ, ω, β, α, γ, δ` of the two-dose SVEIR model: population size,
birth and death rate, first-dose rate, waning of first-dose protection, second-dose rate,
second-dose transfer to immunity, and the transmission, progression, recovery and disease-death
rates. -/
structure Params where
  N : ℝ
  μ : ℝ
  η : ℝ
  ρ : ℝ
  σ : ℝ
  ω : ℝ
  β : ℝ
  α : ℝ
  γ : ℝ
  δ : ℝ

namespace Params

/-- The standing assumptions `N, μ, η, σ, ω, β, α, γ > 0` and `ρ, δ ≥ 0`. -/
structure Admissible (P : Params) : Prop where
  N_pos : 0 < P.N
  μ_pos : 0 < P.μ
  η_pos : 0 < P.η
  ρ_nonneg : 0 ≤ P.ρ
  σ_pos : 0 < P.σ
  ω_pos : 0 < P.ω
  β_pos : 0 < P.β
  α_pos : 0 < P.α
  γ_pos : 0 < P.γ
  δ_nonneg : 0 ≤ P.δ

/-- The closed feasible region `{x = (S, V₁, V₂, E, I) : 0 ≤ xᵢ for all i, S + V₁ + V₂ + E + I ≤ N}`
of the five-compartment subsystem. -/
def feasible (P : Params) : Set State :=
  {x | (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 + x 3 + x 4 ≤ P.N}

/-- The vector field `S' = μN − βSI − (η+μ)S + ρV₁`, `V₁' = ηS − (ρ+σ+μ)V₁`,
`V₂' = σV₁ − (ω+μ)V₂`, `E' = βSI − (α+μ)E`, `I' = αE − (γ+δ+μ)I`; recovery is decoupled. -/
noncomputable def field (P : Params) (x : State) : State :=
  ![P.μ * P.N - P.β * x 0 * x 4 - (P.η + P.μ) * x 0 + P.ρ * x 1,
    P.η * x 0 - (P.ρ + P.σ + P.μ) * x 1,
    P.σ * x 1 - (P.ω + P.μ) * x 2,
    P.β * x 0 * x 4 - (P.α + P.μ) * x 3,
    P.α * x 3 - (P.γ + P.δ + P.μ) * x 4]

/-- The denominator `D = (η+μ)(ρ+σ+μ) − ρη` of the disease-free equilibrium. -/
noncomputable def D (P : Params) : ℝ :=
  (P.η + P.μ) * (P.ρ + P.σ + P.μ) - P.ρ * P.η

/-- The disease-free state `(μN(ρ+σ+μ)/D, μηN/D, μησN/((ω+μ)D), 0, 0)`. -/
noncomputable def diseaseFree (P : Params) : State :=
  ![P.μ * P.N * (P.ρ + P.σ + P.μ) / P.D,
    P.μ * P.η * P.N / P.D,
    P.μ * P.η * P.σ * P.N / ((P.ω + P.μ) * P.D), 0, 0]

/-- New-infection matrix `[[0, βS⁰], [0, 0]]` in the order `(E, I)`, where `S⁰` is the
susceptible coordinate of the disease-free state. -/
noncomputable def F (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, P.β * P.diseaseFree 0; 0, 0]

/-- Transition matrix `[[α+μ, 0], [−α, γ+δ+μ]]` in the order `(E, I)`. -/
noncomputable def V (P : Params) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![P.α + P.μ, 0; -P.α, P.γ + P.δ + P.μ]

/-- The library's spectral-radius reproduction number for this model. -/
noncomputable def R0 (P : Params) : ℝ :=
  MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 P.F P.V

/-- Normalized sensitivity of `R₀` along a parameter variation. -/
noncomputable def sensitivityIndex (P : Params) (p : ℝ) (vary : ℝ → Params) : ℝ :=
  p / P.R0 * deriv (fun q => (vary q).R0) p

end Params

/-- Fitted Bangladesh parameters from Kuddus, Mohiuddin and Rahman (2021), Table 1. -/
noncomputable def bangladesh : Params where
  N := 163046161
  μ := 1 / 70
  η := 0.94
  ρ := 0.6
  σ := 0.93
  ω := 0.8
  β := 7.45 / 10000000
  α := 0.018
  γ := 0.6
  δ := 0.125

theorem bangladesh_admissible : bangladesh.Admissible := by
  constructor <;> norm_num [bangladesh]

end

open Set Matrix
open MathlibExt.Analysis.ODE
open MathlibExt.Biology.Dynamics.PlanarStability
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

private theorem D_expand (P : Params) :
    P.D = P.η * (P.σ + P.μ) + P.μ * (P.ρ + P.σ + P.μ) := by
  unfold Params.D
  ring

private theorem D_pos {P : Params} (h : P.Admissible) : 0 < P.D := by
  rw [D_expand]
  rcases h with ⟨_, hμ, hη, hρ, hσ, _⟩
  positivity

private theorem susceptible_pos {P : Params} (h : P.Admissible) : 0 < P.diseaseFree 0 := by
  have := D_pos h
  rcases h with ⟨hN, hμ, _, hρ, hσ, _⟩
  change 0 < _ / P.D
  positivity

private theorem diseaseFree_field {P : Params} (h : P.Admissible) : P.field P.diseaseFree = 0 := by
  have hD := (D_pos h).ne'
  have hw := (add_pos h.ω_pos h.μ_pos).ne'
  funext i
  fin_cases i <;> simp [Params.field, Params.diseaseFree] <;> field_simp <;>
    unfold Params.D <;> ring

private theorem diseaseFree_feasible {P : Params} (h : P.Admissible) :
    P.diseaseFree ∈ P.feasible := by
  have hD := D_pos h
  have hf := diseaseFree_field h
  have hnon : ∀ i, 0 ≤ P.diseaseFree i := by
    rcases h with ⟨hN, hμ, hη, hρ, hσ, hω, _⟩
    intro i
    fin_cases i <;> dsimp [Params.diseaseFree] <;> positivity
  refine ⟨hnon, ?_⟩
  have h₀ := congr_fun hf 0
  have h₁ := congr_fun hf 1
  have h₂ := congr_fun hf 2
  change P.μ * P.N - P.β * P.diseaseFree 0 * 0 - _ + _ = 0 at h₀
  change P.η * P.diseaseFree 0 - _ = 0 at h₁
  change P.σ * P.diseaseFree 1 - _ = 0 at h₂
  change _ + _ + _ + 0 + 0 ≤ _
  apply le_of_mul_le_mul_left (a := P.μ) _ h.μ_pos
  nlinarith only [h₀, h₁, h₂, mul_nonneg h.ω_pos.le (hnon 2)]

private theorem diseaseFree_unique {P : Params} (h : P.Admissible) {x : State}
    (he : x 3 = 0) (hi : x 4 = 0) (hf : P.field x = 0) : x = P.diseaseFree := by
  have hD := (D_pos h).ne'
  have hw := (add_pos h.ω_pos h.μ_pos).ne'
  have h₀ : P.μ * P.N - P.β * x 0 * x 4 - (P.η + P.μ) * x 0 + P.ρ * x 1 = 0 := congr_fun hf 0
  have h₁ : P.η * x 0 - (P.ρ + P.σ + P.μ) * x 1 = 0 := congr_fun hf 1
  have h₂ : P.σ * x 1 - (P.ω + P.μ) * x 2 = 0 := congr_fun hf 2
  rw [hi, mul_zero, sub_zero] at h₀
  have hv : x 1 = P.μ * P.η * P.N / P.D := by
    apply (eq_div_iff hD).2
    unfold Params.D
    linear_combination -P.η * h₀ - (P.η + P.μ) * h₁
  funext i
  fin_cases i
  · change x 0 = _ / P.D
    apply (eq_div_iff hD).2
    unfold Params.D
    linear_combination -(P.ρ + P.σ + P.μ) * h₀ - P.ρ * h₁
  · exact hv
  · change x 2 = _ / ((P.ω + P.μ) * P.D)
    apply (eq_div_iff (mul_ne_zero hw hD)).2
    linear_combination P.σ * (eq_div_iff hD |>.mp hv) - P.D * h₂
  · exact he
  · exact hi

private theorem infection_nonneg {P : Params} (h : P.Admissible) :
    ∀ i j, 0 ≤ P.F i j := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact le_rfl | exact (mul_pos h.β_pos (susceptible_pos h)).le

private theorem transition_mmatrix {P : Params} (h : P.Admissible) : P.V.IsNonsingularMMatrix := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Params.V, h.α_pos.le]
  · intro z hz
    rcases (mem_spectrum_iff_of_triangular (M := -P.V) (Or.inl (by simp [Params.V])) z).1 hz with
      rfl | rfl <;> simp [Params.V] <;> linarith [h.α_pos, h.μ_pos, h.γ_pos, h.δ_nonneg]

-- The zero second row leaves the first diagonal entry as the only possible nonzero eigenvalue.
private theorem reproduction_two_by_two {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    R0 !![0, b; 0, 0] !![a, 0; -c, d] = c * b / (a * d) := by
  let r := c * b / (a * d)
  have hinv : (!![a, 0; -c, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      !![1 / a, 0; c / (a * d), 1 / d] := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
    ring
  have hK : !![0, b; 0, 0] * !![a, 0; -c, d]⁻¹ = !![r, b / d; 0, 0] := by
    rw [hinv, Matrix.mul_fin_two]
    simp [r, div_eq_mul_inv, mul_comm]
    ring
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![r, b / d; 0, 0]
  have hspec : spectrum ℂ (K.map (algebraMap ℝ ℂ)) = {(r : ℂ), 0} := by
    ext z
    exact mem_spectrum_iff_of_triangular (Or.inr rfl) z
  have hr : 0 < r := by dsimp [r]; positivity
  unfold R0
  rw [hK, spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec]
  rw [show ({(r : ℂ), 0} ∪ {0} : Set ℂ) = {↑r, 0} by ext; simp, iSup_insert, iSup_singleton]
  change _ = r
  simp [Complex.nnNorm_real, abs_of_pos hr]

private theorem reproduction_formula {P : Params} (h : P.Admissible) :
    P.R0 = P.α * P.β * P.diseaseFree 0 / ((P.α + P.μ) * (P.γ + P.δ + P.μ)) := by
  rw [Params.R0, Params.F, Params.V, reproduction_two_by_two (add_pos h.α_pos h.μ_pos)
    (mul_pos h.β_pos (susceptible_pos h)) h.α_pos (by linarith [h.γ_pos, h.δ_nonneg, h.μ_pos])]
  ring

private theorem field_lipschitz (P : Params) : LocallyLipschitz P.field := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [Params.field] <;> fun_prop

-- The cap on total population is the extra face besides the five coordinate faces.
private noncomputable def face : Option (Fin 5) → State →L[ℝ] ℝ
  | none => ∑ i, ContinuousLinearMap.proj i
  | some i => -ContinuousLinearMap.proj i

private def cap (P : Params) : Option (Fin 5) → ℝ
  | none => P.N
  | some _ => 0

private theorem feasible_poly (P : Params) : P.feasible = polyhedron face (cap P) := by
  ext x
  simp only [Params.feasible, polyhedron, mem_ofPred_eq, Option.forall, face, cap,
    ContinuousLinearMap.proj_apply, neg_apply, neg_nonpos,
    Fin.sum_univ_five]
  constructor <;> rintro ⟨h, k⟩ <;>
    exact ⟨by simpa [add_assoc] using k, by simpa [add_assoc] using h⟩

private theorem field_inward {P : Params} (h : P.Admissible) :
    ∀ x ∈ polyhedron face (cap P), ∀ k, face k x = cap P k → face k (P.field x) ≤ 0 := by
  intro x hx k hk
  rw [← feasible_poly] at hx
  obtain ⟨hn, _⟩ := hx
  rcases h with ⟨hN, hμ, hη, hρ, hσ, hω, hβ, hα, hγ, hδ⟩
  cases k with
  | none =>
    simp only [face, cap, Fin.sum_univ_five, _root_.add_apply,
      ContinuousLinearMap.proj_apply] at hk ⊢
    dsimp [Params.field]
    rw [← hk]
    nlinarith only [mul_nonneg hω.le (hn 2), mul_nonneg hγ.le (hn 4), mul_nonneg hδ (hn 4)]
  | some i =>
    change -x i = 0 at hk
    have hi := neg_eq_zero.mp hk
    change -(P.field x i) ≤ 0
    rw [neg_nonpos]
    fin_cases i <;> dsimp [Params.field] at hi ⊢ <;> rw [hi] <;>
      simp only [mul_zero, zero_mul, sub_zero]
    exacts [add_nonneg (mul_pos hμ hN).le (mul_nonneg hρ (hn 1)), mul_nonneg hη.le (hn 0),
      mul_nonneg hσ.le (hn 1), mul_nonneg (mul_nonneg hβ.le (hn 0)) (hn 4), mul_nonneg hα.le (hn 3)]

private theorem feasible_bounded (P : Params) : Bornology.IsBounded P.feasible := by
  apply (Metric.isBounded_Icc (0 : State) (fun _ => P.N)).subset
  rintro x ⟨hn, hsum⟩
  refine ⟨hn, fun i => ?_⟩
  have hi := Finset.single_le_sum (f := x) (fun j _ => hn j) (Finset.mem_univ i)
  rw [Fin.sum_univ_five] at hi
  exact hi.trans (by simpa [add_assoc] using hsum)

private theorem forward_solution {P : Params} (h : P.Admissible) {x₀ : State}
    (hx : x₀ ∈ P.feasible) :
    ∃ x : ℝ → State, x 0 = x₀ ∧ ∀ t, 0 ≤ t → x t ∈ P.feasible ∧ HasDerivAt x (P.field (x t)) t := by
  rw [feasible_poly] at hx ⊢
  exact exists_forward_solution_polyhedron (field_lipschitz P)
    (feasible_poly P ▸ feasible_bounded P) (field_inward h) 0 hx

private theorem segment_unique {P : Params} {T : ℝ} {x y : ℝ → State}
    (hx : IsIntegralCurveOn x (fun _ => P.field) (Icc 0 T))
    (hy : IsIntegralCurveOn y (fun _ => P.field) (Icc 0 T)) (h₀ : x 0 = y 0) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_Icc.image_of_continuousOn hx.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hy.continuousOn)) (field_lipschitz P).locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => P.field)
    (s := fun _ => x '' Icc 0 T ∪ y '' Icc 0 T) (fun _ _ => hK) hx.continuousOn
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hy.continuousOn
    (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) h₀

private noncomputable def linearization (P : Params) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![-(P.η + P.μ), P.ρ, 0, 0, -(P.β * P.diseaseFree 0);
     P.η, -(P.ρ + P.σ + P.μ), 0, 0, 0;
     0, P.σ, -(P.ω + P.μ), 0, 0;
     0, 0, 0, -(P.α + P.μ), P.β * P.diseaseFree 0;
     0, 0, 0, P.α, -(P.γ + P.δ + P.μ)]

private theorem field_derivative (P : Params) : HasFDerivAt P.field
    (LinearMap.toContinuousLinearMap (toLin' (linearization P))) P.diseaseFree := by
  let d := P.diseaseFree
  have proj (i : Fin 5) := hasFDerivAt_apply (𝕜 := ℝ) i d
  have infection := ((proj 0).const_mul P.β).mul (proj 4)
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  case' «0» => convert (((infection.const_sub (P.μ * P.N)).sub ((proj 0).const_mul (P.η + P.μ))).add
      ((proj 1).const_mul P.ρ)) using 1
  case' «1» => convert ((proj 0).const_mul P.η).sub ((proj 1).const_mul (P.ρ + P.σ + P.μ)) using 1
  case' «2» => convert ((proj 1).const_mul P.σ).sub ((proj 2).const_mul (P.ω + P.μ)) using 1
  case' «3» => convert infection.sub ((proj 3).const_mul (P.α + P.μ)) using 1
  case' «4» => convert ((proj 3).const_mul P.α).sub ((proj 4).const_mul (P.γ + P.δ + P.μ)) using 1
  all_goals try rfl
  all_goals
    ext v
    simp [linearization, toLin'_apply, dotProduct, Fin.sum_univ_five, d, Params.diseaseFree]
    ring

-- Project an eigenvector onto the two diagonal planar blocks in succession.
private theorem linearization_hurwitz {P : Params} (h : P.Admissible)
    (hB : (P.F - P.V).IsHurwitz) : (linearization P).IsHurwitz := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-(P.η + P.μ), P.ρ; P.η, -(P.ρ + P.σ + P.μ)]
  have hA : A.IsHurwitz := by
    apply (isHurwitz_iff_trace_neg_and_det_pos A).2
    constructor
    · simp [A, Matrix.trace_fin_two]
      linarith [h.η_pos, h.μ_pos, h.ρ_nonneg, h.σ_pos]
    · have hD := D_pos h
      simp only [A, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_mul_neg]
      exact hD
  intro z hz
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv' : (linearization P).map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
    simpa [Module.End.mem_eigenspace_iff] using hv.1
  have row (i : Fin 5) := congr_fun hv' i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.map_apply, Pi.smul_apply,
    smul_eq_mul] at row
  let vi : Fin 2 → ℂ := ![v 3, v 4]
  by_cases hi : vi = 0
  · have he : v 3 = 0 := congr_fun hi 0
    have hi' : v 4 = 0 := congr_fun hi 1
    let vu : Fin 2 → ℂ := ![v 0, v 1]
    by_cases hu : vu = 0
    · have hs : v 0 = 0 := congr_fun hu 0
      have hv₁ : v 1 = 0 := congr_fun hu 1
      have hv₂ : v 2 ≠ 0 := by
        intro h₂
        apply hv.2
        funext j
        fin_cases j <;> assumption
      have hr : (-(P.ω + P.μ) : ℂ) * v 2 = z * v 2 := by
        simpa [linearization, hv₁] using row 2
      have hz' := mul_right_cancel₀ hv₂ hr
      rw [← hz']
      simp
      linarith [h.ω_pos, h.μ_pos]
    · apply hA z ((mem_spectrum_iff_exists_mulVec_eq_smul A z).2 ⟨vu, hu, ?_⟩)
      funext j
      fin_cases j
      · simpa [A, vu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearization, hi'] using row 0
      · simpa [A, vu, Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearization] using row 1
  · apply hB z ((mem_spectrum_iff_exists_mulVec_eq_smul _ z).2 ⟨vi, hi, ?_⟩)
    funext j
    fin_cases j
    · simpa [Params.F, Params.V, vi, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        linearization] using row 3
    · simpa [Params.F, Params.V, vi, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        linearization] using row 4

private theorem subcritical {P : Params} (h : P.Admissible) (hR : P.R0 < 1) :
    (∀ ε > 0, ∃ r > 0, ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → State,
      IsIntegralCurveOn x (fun _ => P.field) (Icc 0 T) →
      x 0 ∈ P.feasible → ‖x 0 - P.diseaseFree‖ < r →
      ∀ t ∈ Icc 0 T, ‖x t - P.diseaseFree‖ < ε) ∧
    (∃ r > 0, ∀ x : ℝ → State, IsIntegralCurveOn x (fun _ => P.field) (Ici 0) →
      x 0 ∈ P.feasible → ‖x 0 - P.diseaseFree‖ < r → Tendsto x atTop (𝓝 P.diseaseFree)) := by
  have hblock := (isHurwitz_sub_iff_R0_lt_one (infection_nonneg h)
    (transition_mmatrix h)).2 hR
  obtain ⟨r, C, a, hr, hC, ha, decay⟩ :=
    LinearizedStability.globalSolution_decay_of_hasFDerivAt (diseaseFree_field h)
      (field_derivative P) (linearization_hurwitz h hblock)
  have bound {T : ℝ} {x : ℝ → State} (hx : IsIntegralCurveOn x (fun _ => P.field) (Icc 0 T))
      (h₀ : x 0 ∈ P.feasible) (hr₀ : ‖x 0 - P.diseaseFree‖ < r) {t : ℝ} (ht : t ∈ Icc 0 T) :
      ‖x t - P.diseaseFree‖ ≤ C * Real.exp (-(a * t)) * ‖x 0 - P.diseaseFree‖ := by
    obtain ⟨y, hy₀, hy⟩ := forward_solution h h₀
    have heq := segment_unique hx (fun s hs => (hy s hs.1).2.hasDerivWithinAt) hy₀.symm ht
    rw [heq, ← hy₀]
    exact decay y (fun s hs => (hy s hs).2) (hy₀ ▸ hr₀) t ht.1
  constructor
  · intro ε hε
    refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), fun T _ x hx h₀ hs t ht => ?_⟩
    obtain ⟨hsr, hsc⟩ := lt_min_iff.mp hs
    calc ‖x t - P.diseaseFree‖ ≤ _ := bound hx h₀ hsr ht
      _ ≤ C * 1 * ‖x 0 - P.diseaseFree‖ := by
        gcongr
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le ht.1))
      _ < ε := by simpa [mul_comm C] using (lt_div_iff₀ hC).mp hsc
  · refine ⟨r, hr, fun x hx h₀ hs => ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl : Tendsto (fun t : ℝ => C * Real.exp (-(a * t)) * ‖x 0 - P.diseaseFree‖)
        atTop (𝓝 0) := by
      simpa [neg_mul] using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))).const_mul C).mul_const
          ‖x 0 - P.diseaseFree‖
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact bound (hx.mono Icc_subset_Ici_self) h₀ hs (right_mem_Icc.mpr ht)

-- Transfer a small amount from the susceptible to the exposed compartment. This perturbation
-- stays in the feasible region even if the equilibrium lies on the total-population face.
private theorem nearby_exposed {P : Params} (h : P.Admissible) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ P.feasible, ‖y - P.diseaseFree‖ < r ∧ 0 < y 3 := by
  let d := P.diseaseFree
  let e := min r (d 0) / 2
  have hm : 0 < min r (d 0) := lt_min hr (susceptible_pos h)
  have he : 0 < e := half_pos hm
  have her : e < r := (half_lt_self hm).trans_le (min_le_left ..)
  have hes : e < d 0 := (half_lt_self hm).trans_le (min_le_right ..)
  let y : State := ![d 0 - e, d 1, d 2, e, 0]
  obtain ⟨hn, hcap⟩ := diseaseFree_feasible h
  refine ⟨y, ⟨?_, ?_⟩, ?_, he⟩
  · intro i
    fin_cases i
    exacts [(sub_pos.mpr hes).le, hn 1, hn 2, he.le, le_rfl]
  · change d 0 - e + d 1 + d 2 + e + 0 ≤ P.N
    change d 0 + d 1 + d 2 + 0 + 0 ≤ P.N at hcap
    linarith
  · apply (pi_norm_lt_iff hr).2
    intro i
    fin_cases i <;> simp [y, d, Params.diseaseFree, Real.norm_eq_abs, abs_of_pos he, her, hr]

private theorem growth_weights {P : Params} (h : P.Admissible) (hR : 1 < P.R0) :
    ∃ k > 0, ∃ ε > 0, ∃ c > 0, c ≤ k * P.α - (P.α + P.μ) ∧
      c * k ≤ P.β * (P.diseaseFree 0 - ε) - k * (P.γ + P.δ + P.μ) := by
  let a := P.α + P.μ
  let d := P.γ + P.δ + P.μ
  have ha : 0 < a := add_pos h.α_pos h.μ_pos
  have hd : 0 < d := by dsimp [d]; linarith [h.γ_pos, h.δ_nonneg, h.μ_pos]
  rw [reproduction_formula h] at hR
  have hsep : a / P.α < P.β * P.diseaseFree 0 / d := by
    apply (div_lt_div_iff₀ h.α_pos hd).2
    nlinarith only [(lt_div_iff₀ (mul_pos ha hd)).mp hR]
  obtain ⟨k, hlow, hhigh⟩ := exists_between hsep
  have hk := (div_pos ha h.α_pos).trans hlow
  have h₁ := (div_lt_iff₀ h.α_pos).mp hlow
  have h₂ := (lt_div_iff₀ hd).mp hhigh
  let ε := (P.β * P.diseaseFree 0 - k * d) / (2 * P.β)
  have hε : 0 < ε := div_pos (sub_pos.mpr h₂) (mul_pos two_pos h.β_pos)
  have margin : 0 < P.β * (P.diseaseFree 0 - ε) - k * d := by
    have heq := (div_mul_cancel₀ (P.β * P.diseaseFree 0 - k * d) (mul_pos two_pos h.β_pos).ne')
    change ε * (2 * P.β) = _ at heq
    nlinarith only [heq, h₂]
  let c := min (k * P.α - a) ((P.β * (P.diseaseFree 0 - ε) - k * d) / k)
  exact ⟨k, hk, ε, hε, c, lt_min (sub_pos.mpr h₁) (div_pos margin hk), min_le_left ..,
    (le_div_iff₀ hk).mp (min_le_right ..)⟩

private theorem supercritical {P : Params} (h : P.Admissible) (hR : 1 < P.R0) :
    ∃ ε > 0, ∀ r > 0, ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → State,
      IsIntegralCurveOn x (fun _ => P.field) (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, x t ∈ P.feasible) ∧
      ‖x 0 - P.diseaseFree‖ < r ∧ ε ≤ ‖x T - P.diseaseFree‖ := by
  obtain ⟨k, hk, ε, hε, c, hc, h₁, h₂⟩ := growth_weights h hR
  refine ⟨ε, hε, fun r hr => ?_⟩
  obtain ⟨y, hy, hyr, hEy⟩ := nearby_exposed h (lt_min hr hε)
  obtain ⟨x, hx₀, hx⟩ := forward_solution h hy
  suffices hexit : ∃ T > 0, ε ≤ ‖x T - P.diseaseFree‖ by
    obtain ⟨T, hT, hdist⟩ := hexit
    exact ⟨T, hT, x, fun t ht => (hx t ht.1).2.hasDerivWithinAt, fun t ht => (hx t ht.1).1,
      hx₀ ▸ hyr.trans_le (min_le_left ..), hdist⟩
  by_contra! hstay
  have near (t : ℝ) (ht : 0 ≤ t) : ‖x t - P.diseaseFree‖ < ε := by
    rcases ht.eq_or_lt with rfl | ht
    · exact hx₀ ▸ hyr.trans_le (min_le_right ..)
    · exact hstay t ht
  let u := fun t => x t 3 + k * x t 4
  let w := fun t => P.field (x t) 3 + k * P.field (x t) 4
  have hu (t : ℝ) (ht : 0 ≤ t) : HasDerivAt u (w t) t :=
    (hasDerivAt_pi.mp (hx t ht).2 3).add ((hasDerivAt_pi.mp (hx t ht).2 4).const_mul k)
  have grows (t : ℝ) (ht : 0 ≤ t) : c * u t ≤ w t := by
    have hS := (pi_norm_lt_iff hε).mp (near t ht) 0
    change |x t 0 - P.diseaseFree 0| < ε at hS
    have hlo : P.diseaseFree 0 - ε ≤ x t 0 := by linarith [(abs_lt.mp hS).1]
    have hcoef := mul_le_mul_of_nonneg_left hlo h.β_pos.le
    have hn := (hx t ht).1.1
    change c * (x t 3 + k * x t 4) ≤ P.β * x t 0 * x t 4 - (P.α + P.μ) * x t 3 +
      k * (P.α * x t 3 - (P.γ + P.δ + P.μ) * x t 4)
    linarith only [mul_le_mul_of_nonneg_right h₁ (hn 3), mul_le_mul_of_nonneg_right h₂ (hn 4),
      mul_le_mul_of_nonneg_right hcoef (hn 4)]
  have hinit : 0 < u 0 := by
    dsimp [u]; rw [hx₀]
    exact add_pos_of_pos_of_nonneg hEy (mul_nonneg hk.le (hy.1 4))
  have lim : Tendsto (fun t : ℝ => Real.exp (c * t) * u 0) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const hinit
  obtain ⟨t, ht, hgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (lim (eventually_gt_atTop ((1 + k) * ε)))).exists
  have lower := le_exp_mul_of_hasDerivWithinAt_Ici (a := -c) (u := fun s => -u s)
    (fun s hs => (hu s hs).neg.hasDerivWithinAt) (fun s hs => by simpa using grows s hs) ht
  have hE := (pi_norm_lt_iff hε).mp (near t ht) 3
  have hI := (pi_norm_lt_iff hε).mp (near t ht) 4
  change |x t 3 - 0| < ε at hE
  change |x t 4 - 0| < ε at hI
  simp only [sub_zero, abs_lt] at hE hI
  simp only [neg_neg, mul_neg, neg_le_neg_iff] at lower
  change _ ≤ x t 3 + k * x t 4 at lower
  change (1 + k) * ε < Real.exp (c * t) * u 0 at hgt
  linarith only [hgt, lower, hE.2, mul_lt_mul_of_pos_left hI.2 hk]

private noncomputable def explicitR (P : Params) : ℝ :=
  P.α * P.β * P.μ * P.N * (P.ρ + P.σ + P.μ) /
    ((P.α + P.μ) * (P.γ + P.δ + P.μ) * P.D)

private theorem reproduction_explicit {P : Params} (h : P.Admissible) : P.R0 = explicitR P := by
  rw [reproduction_formula h]
  dsimp [explicitR, Params.diseaseFree]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private theorem reproduction_pos {P : Params} (h : P.Admissible) : 0 < P.R0 := by
  rw [reproduction_formula h]
  exact div_pos (mul_pos (mul_pos h.α_pos h.β_pos) (susceptible_pos h))
    (mul_pos (add_pos h.α_pos h.μ_pos) (by linarith [h.γ_pos, h.δ_nonneg, h.μ_pos]))

private theorem dose_mono {P : Params} (h : P.Admissible) :
    (∀ η' : ℝ, P.η < η' → ({P with η := η'}).diseaseFree 0 < P.diseaseFree 0 ∧
      ({P with η := η'}).R0 < P.R0) ∧
    (0 < P.ρ → ∀ σ' : ℝ, P.σ < σ' → ({P with σ := σ'}).diseaseFree 0 < P.diseaseFree 0 ∧
      ({P with σ := σ'}).R0 < P.R0) := by
  have denom := mul_pos (add_pos h.α_pos h.μ_pos) (show 0 < P.γ + P.δ + P.μ by
    linarith [h.γ_pos, h.δ_nonneg, h.μ_pos])
  have transfer {Q : Params} (hq : Q.Admissible) (ha : Q.α = P.α) (hb : Q.β = P.β)
      (hm : Q.μ = P.μ) (hg : Q.γ = P.γ) (hd : Q.δ = P.δ)
      (hs : Q.diseaseFree 0 < P.diseaseFree 0) : Q.R0 < P.R0 := by
    rw [reproduction_formula hq, reproduction_formula h,
      ha, hb, hm, hg, hd]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hs (mul_pos h.α_pos h.β_pos)) denom
  constructor
  · intro q hq
    let Q := {P with η := q}
    have had : Q.Admissible := {h with η_pos := h.η_pos.trans hq}
    suffices hs : Q.diseaseFree 0 < P.diseaseFree 0 from ⟨hs, transfer had rfl rfl rfl rfl rfl hs⟩
    change P.μ * P.N * (P.ρ + P.σ + P.μ) / Q.D < _ / P.D
    have hsum : 0 < P.ρ + P.σ + P.μ := by linarith [h.ρ_nonneg, h.σ_pos, h.μ_pos]
    apply div_lt_div_of_pos_left (mul_pos (mul_pos h.μ_pos h.N_pos) hsum) (D_pos h)
    rw [D_expand, D_expand Q]
    exact add_lt_add_left (mul_lt_mul_of_pos_right hq (add_pos h.σ_pos h.μ_pos)) _
  · intro hρ q hq
    let Q := {P with σ := q}
    have had : Q.Admissible := {h with σ_pos := h.σ_pos.trans hq}
    suffices hs : Q.diseaseFree 0 < P.diseaseFree 0 from ⟨hs, transfer had rfl rfl rfl rfl rfl hs⟩
    apply (div_lt_div_iff₀ (D_pos had) (D_pos h)).2
    change P.μ * P.N * (P.ρ + q + P.μ) * P.D < P.μ * P.N * (P.ρ + P.σ + P.μ) * Q.D
    simp only [Q, Params.D]
    nlinarith only [mul_pos (mul_pos (mul_pos (mul_pos h.μ_pos h.N_pos) hρ) h.η_pos)
      (sub_pos.mpr hq)]

private theorem second_dose_derivative {P : Params} (h : P.Admissible) :
    HasDerivAt (fun σ : ℝ => ({P with σ := σ}).diseaseFree 0)
      (-(P.μ * P.N * P.ρ * P.η) / P.D ^ 2) P.σ := by
  have hd := ((hasDerivAt_id P.σ).const_add P.ρ).add_const P.μ
  apply ((hd.const_mul (P.μ * P.N)).div
    ((hd.const_mul (P.η + P.μ)).sub_const (P.ρ * P.η)) (D_pos h).ne').congr_deriv
  dsimp [Params.D]
  ring

private theorem transmission_derivative {P : Params} (h : P.Admissible) :
    HasDerivAt (fun β : ℝ => ({P with β := β}).R0) (P.R0 / P.β) P.β := by
  let k := P.α * P.diseaseFree 0 / ((P.α + P.μ) * (P.γ + P.δ + P.μ))
  have hg : (fun q => ({P with β := q}).R0) =ᶠ[𝓝 P.β] (fun q => q * k) := by
    filter_upwards [lt_mem_nhds h.β_pos] with q hq
    have hq' : ({P with β := q}).Admissible := {h with β_pos := hq}
    rw [reproduction_formula hq']
    change P.α * q * P.diseaseFree 0 / _ = q * k
    dsimp [k]
    ring
  apply (((hasDerivAt_id P.β).mul_const k).congr_of_eventuallyEq hg).congr_deriv
  rw [reproduction_formula h]
  dsimp [k]
  field_simp [h.β_pos.ne']

-- Use the rational formula on an open interval about each positive fitted parameter.
private theorem fitted_index {p : ℝ} (hp : 0 < p) (vary : ℝ → Params)
    (h : ∀ q > 0, (vary q).Admissible) :
    bangladesh.sensitivityIndex p vary =
      p / explicitR bangladesh * deriv (fun q => explicitR (vary q)) p := by
  have heq : (fun q => (vary q).R0) =ᶠ[𝓝 p] (fun q => explicitR (vary q)) :=
    (lt_mem_nhds hp).mono fun q hq => reproduction_explicit (h q hq)
  rw [Params.sensitivityIndex, heq.deriv_eq, reproduction_explicit bangladesh_admissible]

private theorem fitted_ranking :
    (let B := bangladesh
     let χβ := B.sensitivityIndex B.β (fun β => {B with β := β})
     let χα := B.sensitivityIndex B.α (fun α => {B with α := α})
     let χρ := B.sensitivityIndex B.ρ (fun ρ => {B with ρ := ρ})
     let χη := B.sensitivityIndex B.η (fun η => {B with η := η})
     let χσ := B.sensitivityIndex B.σ (fun σ => {B with σ := σ})
     let χγ := B.sensitivityIndex B.γ (fun γ => {B with γ := γ})
     let χδ := B.sensitivityIndex B.δ (fun δ => {B with δ := δ})
     χβ = 1 ∧
     |χα| < |χβ| ∧ |χρ| < |χβ| ∧ |χη| < |χβ| ∧
     |χσ| < |χβ| ∧ |χγ| < |χβ| ∧ |χδ| < |χβ| ∧
     |χα| < |χη| ∧ |χρ| < |χη| ∧ |χσ| < |χη| ∧
     |χγ| < |χη| ∧ |χδ| < |χη|) := by
  dsimp only
  repeat' rw [fitted_index (by norm_num [bangladesh]) _ (by
    intro q hq
    constructor <;> norm_num [bangladesh]
    positivity)]
  dsimp only [explicitR, Params.D, bangladesh]
  simp (disch := first | fun_prop | norm_num) only [deriv_fun_div, deriv_fun_mul, deriv_fun_add,
    deriv_fun_sub, deriv_const, deriv_id'']
  norm_num

public section

/-- **Disease-free threshold for the two-dose SVEIR measles model.** The disease-free
state is the unique equilibrium with no exposed or infectious individuals, and its
next-generation spectral radius has the displayed formula. It is locally asymptotically
stable for `R₀ < 1` and unstable for `R₀ > 1`, relative to the closed feasible region.
Solution existence and forward feasibility are included; stability quantifies over finite
solution segments, attraction over global solutions, and instability over finite segments
escaping a fixed neighbourhood. No conclusion is asserted at `R₀ = 1`.
Increasing the first-dose rate lowers `S⁰` and `R₀`; increasing the second-dose rate does
so when first-dose protection wanes. The second-dose derivative and the normalized
transmission sensitivity are also stated. At the Table 1 fitted parameters for Bangladesh
(2000–2019), `2.2 < R₀ < 2.25`; the transmission sensitivity is `1` and largest in
absolute value among `β, α, ρ, η, σ, γ, δ`, with the first-dose sensitivity second.
These bounds use the displayed formula rather than the source's inconsistent estimate.

Source: M. A. Kuddus, M. Mohiuddin and A. Rahman, "Mathematical analysis of a measles
transmission dynamics model in Bangladesh with double dose vaccination", Scientific
Reports 11 (2021), 16571, Eqs. (2)–(13), Results, Lemma 1, Table 1 and sensitivity analysis.
https://doi.org/10.1038/s41598-021-95913-8 -/
theorem diseaseFree_threshold (P : Params) (hP : P.Admissible) :
    0 < P.D ∧
    P.D = P.η * (P.σ + P.μ) + P.μ * (P.ρ + P.σ + P.μ) ∧
    P.diseaseFree ∈ P.feasible ∧ P.field P.diseaseFree = 0 ∧
    (∀ e : State, e ∈ P.feasible → e 3 = 0 → e 4 = 0 → P.field e = 0 →
      e = P.diseaseFree) ∧
    (∀ i j, 0 ≤ P.F i j) ∧ P.V.IsNonsingularMMatrix ∧
    P.R0 = P.α * P.β * P.diseaseFree 0 / ((P.α + P.μ) * (P.γ + P.δ + P.μ)) ∧
    P.R0 = P.α * P.β * P.μ * P.N * (P.ρ + P.σ + P.μ) /
      ((P.α + P.μ) * (P.γ + P.δ + P.μ) * P.D) ∧
    (∀ x₀ ∈ P.feasible, ∃ x : ℝ → State, x 0 = x₀ ∧
      IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → x t ∈ P.feasible) ∧
    (P.R0 < 1 →
      (∀ ε > 0, ∃ r > 0, ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → State,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Icc 0 T) →
        x 0 ∈ P.feasible → ‖x 0 - P.diseaseFree‖ < r →
        ∀ t ∈ Set.Icc 0 T, ‖x t - P.diseaseFree‖ < ε) ∧
      (∃ r > 0, ∀ x : ℝ → State,
        IsIntegralCurveOn x (fun _ => P.field) (Set.Ici 0) →
        x 0 ∈ P.feasible → ‖x 0 - P.diseaseFree‖ < r →
        Tendsto x atTop (𝓝 P.diseaseFree))) ∧
    (1 < P.R0 → ∃ ε > 0, ∀ r > 0, ∃ T : ℝ, 0 < T ∧ ∃ x : ℝ → State,
      IsIntegralCurveOn x (fun _ => P.field) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ P.feasible) ∧
      ‖x 0 - P.diseaseFree‖ < r ∧ ε ≤ ‖x T - P.diseaseFree‖) ∧
    (∀ η' : ℝ, P.η < η' →
      ({P with η := η'}).diseaseFree 0 < P.diseaseFree 0 ∧
      ({P with η := η'}).R0 < P.R0) ∧
    (0 < P.ρ → ∀ σ' : ℝ, P.σ < σ' →
      ({P with σ := σ'}).diseaseFree 0 < P.diseaseFree 0 ∧
      ({P with σ := σ'}).R0 < P.R0) ∧
    HasDerivAt (fun σ : ℝ => ({P with σ := σ}).diseaseFree 0)
      (-(P.μ * P.N * P.ρ * P.η) / P.D ^ 2) P.σ ∧
    HasDerivAt (fun β : ℝ => ({P with β := β}).R0) (P.R0 / P.β) P.β ∧
    P.β / P.R0 * deriv (fun β : ℝ => ({P with β := β}).R0) P.β = 1 ∧
    (2.2 < bangladesh.R0 ∧ bangladesh.R0 < 2.25) ∧
    (let B := bangladesh
     let χβ := B.sensitivityIndex B.β (fun β => {B with β := β})
     let χα := B.sensitivityIndex B.α (fun α => {B with α := α})
     let χρ := B.sensitivityIndex B.ρ (fun ρ => {B with ρ := ρ})
     let χη := B.sensitivityIndex B.η (fun η => {B with η := η})
     let χσ := B.sensitivityIndex B.σ (fun σ => {B with σ := σ})
     let χγ := B.sensitivityIndex B.γ (fun γ => {B with γ := γ})
     let χδ := B.sensitivityIndex B.δ (fun δ => {B with δ := δ})
     χβ = 1 ∧
     |χα| < |χβ| ∧ |χρ| < |χβ| ∧ |χη| < |χβ| ∧
     |χσ| < |χβ| ∧ |χγ| < |χβ| ∧ |χδ| < |χβ| ∧
     |χα| < |χη| ∧ |χρ| < |χη| ∧ |χσ| < |χη| ∧
     |χγ| < |χη| ∧ |χδ| < |χη|) := by
  obtain ⟨hη, hσ⟩ := dose_mono hP
  have hβ := transmission_derivative hP
  refine ⟨D_pos hP, D_expand P, diseaseFree_feasible hP, diseaseFree_field hP,
    fun _ _ he hi hf => diseaseFree_unique hP he hi hf,
    infection_nonneg hP, transition_mmatrix hP,
    reproduction_formula hP, reproduction_explicit hP, ?_,
    subcritical hP, supercritical hP, hη, hσ, second_dose_derivative hP, hβ, ?_, ?_, fitted_ranking⟩
  · intro x₀ hx₀
    obtain ⟨x, hx, h⟩ := forward_solution hP hx₀
    exact ⟨x, hx, fun t ht => (h t ht).2.hasDerivWithinAt, fun t ht => (h t ht).1⟩
  · rw [hβ.deriv]
    field_simp [hP.β_pos.ne', (reproduction_pos hP).ne']
  · rw [reproduction_explicit bangladesh_admissible]
    norm_num [explicitR, bangladesh, Params.D]

end

end WantedExt.Biology.TwoDoseMeaslesThresholdWanted
