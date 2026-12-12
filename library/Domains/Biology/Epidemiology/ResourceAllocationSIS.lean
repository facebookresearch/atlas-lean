/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Resource allocation for epidemic control across SIS sub-populations

For `n` independent sub-populations whose infected fractions obey
`dIᵢ/dt = βᵢ Iᵢ (1 - Iᵢ) - Iᵢ - ηᵢ min (Iᵢ, γᵢ)` with time scaled so that the untreated recovery
rate is `1`, Dangerfield, Vyska and Gilligan study when treatment should be concentrated and give a
knapsack approximation for selecting sub-populations.

This module states the algebraic pieces of that argument: the untreated and fully treated levels,
the larger-root formula of the constant-treatment equation, one branch of the saturation
threshold, the concavity of the unsaturated burden in the budget share, a sign fact about
matrices, and the budget identity for the printed shares.

## Main definitions

* `Params`: one sub-population's transmission rate, treatment rate, size and per-host cost.
* `untreatedEndemic`, `treatedEndemic`: the levels `C₀ = 1 - 1/β` and `C_T = 1 - (1+η)/β`.
* `unsaturatedEquilibrium`: the formula `½(C₀ + √(C₀² - 4ηγ/β))`, for
  admissible parameters a root of the constant-treatment equation when the discriminant is
  nonnegative.
* `quadraticThresholdBranch`: the quadratic branch `(β/η) I₀ (C₀ - I₀)` of the formal saturation
  threshold (Table 2, middle row), not the full piecewise threshold.
* `knapsackValue`, `knapsackWeight`: the level difference `C₀ - C_T` times the number of hosts, and
  the formal threshold budget `k γ_C N`, not a guarantee of saturation at equality. For admissible
  parameters and a positive treated endemic level, that is for `0 < η < β - 1`, the value counts the
  hosts saved when the prevalence converges to that level.

## What is not stated here

The convergence of trajectories to the saturated level, the structure of every optimal
allocation, the bound on the knapsack approximation and the paper's numerical comparisons need a
dynamical and optimization development this module does not contain, and are left as follow-up
work.

## Main results

* `unsaturatedEquilibrium_isRoot`: for admissible parameters and a nonnegative discriminant, that
  expression is a zero of the constant-treatment field
  `β I (1 - I) - I - η γ`, which is the model's field only where `γ ≤ I`. Nothing here proves that
  trajectories converge to it.
* `untreatedEndemic_sub_treatedEndemic`: the algebraic level difference `C₀ - C_T = η/β`; the
  knapsack value is `N (C₀ - C_T)`. Reading it as the reduction to a positive treated endemic level
  requires `0 < η < β - 1` and convergence to that level.
* `treatedEndemic_lt_half_iff`: for admissible parameters, the bistability condition
  `η > (β-1)/2` is `C_T < C₀/2`.
* `concaveOn_unsaturatedEquilibrium`: for `N ≥ 0` the unsaturated burden is concave in the budget
  share on the domain where the discriminant is nonnegative. This follows from concavity of the
  square root applied to the expression in Eq. (9). The paper instead analyses the Hessian at the
  interior critical point. No optimization conclusion is proved here.
* `quadraticThresholdBranch_le`, `quadraticThresholdBranch_eq_max_iff`: for admissible parameters
  the quadratic branch is at most `β C₀²/(4η)`, the value of the third row of Table 2, with equality
  exactly at its vertex `I₀ = C₀/2`.
* `not_posSemidef_of_diag_neg`: a real matrix with a negative diagonal entry is not positive
  semidefinite. This is a separate sufficient test for failure of positive semidefiniteness. The
  paper uses a negative eigenvalue argument in Appendix B; the Hessian of the objective is not
  formalized here.
* `sum_interiorCritical`: for `∑ b ≠ 0` the shares of Eq. (12) sum to one. That they are a critical
  point of the objective is not proved here.

## References

* C. E. Dangerfield, M. Vyska and C. A. Gilligan, "Resource allocation for epidemic control
  across multiple sub-populations", Bulletin of Mathematical Biology 81 (2019) 1731–1759,
  Eqs. (1)–(3) and (8)–(25) and Appendix A.
-/

open Real

namespace Domains.Biology.Epidemiology.ResourceAllocationSIS

/-- One sub-population: transmission rate `beta`, extra recovery rate `eta` under treatment,
host count `size` and per-host treatment cost `cost`, with time scaled so that the untreated
recovery rate is `1`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, "Resource allocation for epidemic control
across multiple sub-populations", Bulletin of Mathematical Biology 81 (2019) 1731–1759, Eq. (1)
and Sect. 2. -/
structure Params where
  /-- Transmission rate; larger than the scaled recovery rate `1` when `Params.Admissible` holds. -/
  beta : ℝ
  /-- Extra recovery rate provided by treatment. -/
  eta : ℝ
  /-- Number of hosts. -/
  size : ℝ
  /-- Treatment cost per host. -/
  cost : ℝ

/-- The sub-population is admissible when `β > 1`, `η > 0` and the size and cost are positive.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 2. -/
structure Params.Admissible (p : Params) : Prop where
  /-- Transmission exceeds the scaled recovery rate. -/
  one_lt_beta : 1 < p.beta
  /-- Treatment adds recovery. -/
  eta_pos : 0 < p.eta
  /-- The sub-population is nonempty. -/
  size_pos : 0 < p.size
  /-- Treating a host costs something. -/
  cost_pos : 0 < p.cost

/-- For admissible parameters, the untreated endemic level `C₀ = 1 - 1/β`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 2, around Eq. (5), and Table 1. -/
noncomputable def untreatedEndemic (p : Params) : ℝ := 1 - 1 / p.beta

/-- For admissible parameters, the fully treated endemic level `C_T = 1 - (1+η)/β`, the algebraic
root of the fully treated equation. It is a positive prevalence only when `η < β - 1`; admissibility
allows `η ≥ β - 1`, where the expression is nonpositive and carries no epidemiological reading.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 2, around Eq. (5), and Table 1. -/
noncomputable def treatedEndemic (p : Params) : ℝ := 1 - (1 + p.eta) / p.beta

/-- The right-hand side `β I (1 - I) - I - η min (I, γ)` of the treated SIS equation.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (1). -/
noncomputable def field (p : Params) (gamma I : ℝ) : ℝ :=
  p.beta * I * (1 - I) - I - p.eta * min I gamma

/-- The formula `½(C₀ + √(C₀² - 4ηγ/β))`. When `β ≠ 0` and the discriminant `C₀² - 4ηγ/β` is
nonnegative it is the larger root of the constant-treatment equation, which is the model's equation
only where the treated fraction `γ` is at most the prevalence; otherwise Lean's totalized square
root makes it a formula with no such reading. For admissible parameters, a strictly positive
discriminant and a root strictly above `γ`, the root is the locally attracting equilibrium of the
source; attraction is not proved here.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Appendix A, Eqs. (33) and (35). -/
noncomputable def unsaturatedEquilibrium (p : Params) (gamma : ℝ) : ℝ :=
  (untreatedEndemic p + √(untreatedEndemic p ^ 2 - 4 * p.eta * gamma / p.beta)) / 2

/-- For admissible parameters, the quadratic branch `(β/η) I₀ (C₀ - I₀)` of the saturation
threshold: the treated fraction at which `I₀` solves the constant-treatment equation, the distinct
smaller (unstable) root for `C_T < I₀ < C₀/2` and the double root at `I₀ = C₀/2`. It is a threshold
on the treatment needed, not a guarantee of saturation at equality.

This is one row of the source's Table 2, the regime `η > (β-1)/2` with `C_T < I₀ ≤ C₀/2` (the table
prints `I₀ < C_T` strictly for the row below it, so the endpoint here is the matching algebraic one,
not a printed case). It is not the full threshold `γ_C`: for `I₀ < C_T`, and whenever `η < (β-1)/2`,
the source's threshold is `C_T`, and for `η > (β-1)/2` with `I₀ > C₀/2` it is the constant
`β C₀²/(4η)`. Outside its row this expression can disagree with `γ_C` (for `β = 2`, `η = 3/4`,
`I₀ = 3/8` it gives `1/8` while the source's threshold is `1/6`).

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.1, Eq. (7) and Table 2. -/
noncomputable def quadraticThresholdBranch (p : Params) (I₀ : ℝ) : ℝ :=
  p.beta / p.eta * I₀ * (untreatedEndemic p - I₀)

/-- The value of the knapsack item: the algebraic level difference `C₀ - C_T = η/β`, multiplied by
the number of hosts. For a positive treated endemic level `C_T`, that is for `0 < η < β - 1`, it is
the number of hosts saved by saturating when the prevalence converges to `C_T`; for `β = η = 2`,
`C_T = -1/2`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (24). -/
noncomputable def knapsackValue (p : Params) : ℝ :=
  (untreatedEndemic p - treatedEndemic p) * p.size

/-- The weight of the knapsack item: the formal threshold budget `k γ_C N`, where `γ_C` is the
threshold of Table 2, not a guarantee of saturation at equality.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Eq. (25). -/
noncomputable def knapsackWeight (p : Params) (gammaC : ℝ) : ℝ :=
  p.cost * gammaC * p.size

/-- **The larger root is a zero of the constant-treatment field.** For admissible parameters, where
the prevalence stays above the treated fraction `γ`, the model's field is `β I (1 - I) - I - η γ`,
and `unsaturatedEquilibrium` is its larger zero whenever the discriminant is nonnegative. This says
nothing about the field with the `min`, nor about convergence to this root.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Appendix A, Eqs. (33) and (35). -/
theorem unsaturatedEquilibrium_isRoot {p : Params} (hp : p.Admissible) {gamma : ℝ}
    (hd : 0 ≤ untreatedEndemic p ^ 2 - 4 * p.eta * gamma / p.beta) :
    letI I := unsaturatedEquilibrium p gamma
    p.beta * I * (1 - I) - I - p.eta * gamma = 0 := by
  have hβ : p.beta ≠ 0 := (lt_trans zero_lt_one hp.one_lt_beta).ne'
  set C := untreatedEndemic p with hC
  set s := √(C ^ 2 - 4 * p.eta * gamma / p.beta) with hs
  have hsq : s ^ 2 = C ^ 2 - 4 * p.eta * gamma / p.beta := Real.sq_sqrt hd
  have hCβ : p.beta * C = p.beta - 1 := by
    rw [hC, untreatedEndemic]
    field_simp
  have h4 : p.beta * (4 * p.eta * gamma / p.beta) = 4 * p.eta * gamma := by
    field_simp
  have hdiff : s ^ 2 - C ^ 2 = -(4 * p.eta * gamma / p.beta) := by rw [hsq]; ring
  have hzero : p.beta - 1 - p.beta * C = 0 := by rw [hCβ]; ring
  change p.beta * ((C + s) / 2) * (1 - (C + s) / 2) - (C + s) / 2 - p.eta * gamma = 0
  have key : p.beta * ((C + s) / 2) * (1 - (C + s) / 2) - (C + s) / 2 - p.eta * gamma
      = (p.beta - 1 - p.beta * C) * (C + s) / 2
        - p.beta * (s ^ 2 - C ^ 2) / 4 - p.eta * gamma := by ring
  rw [key, hzero, hdiff]
  field_simp
  ring

/-- **Difference of the untreated and treated levels.** `C₀ - C_T = η/β`. Multiplied by the number
of hosts this is the knapsack value. It is the prevalence reduction from saturating when
`0 < η < β - 1` and the prevalence converges to `C_T`.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 2 around Eq. (5), Table 1, and Eq. (24). -/
theorem untreatedEndemic_sub_treatedEndemic (p : Params) :
    untreatedEndemic p - treatedEndemic p = p.eta / p.beta := by
  rw [untreatedEndemic, treatedEndemic]
  ring

/-- **The bistability condition.** For an admissible sub-population, `η > (β - 1)/2` holds exactly
when the fully treated level lies below half the untreated level, `C_T < C₀/2`.

Derived here: the source states the bistability condition as `η > (β - 1)/2` and uses the
threshold `C₀/2` separately; their equivalence is proved here.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.1 and Table 2. -/
theorem treatedEndemic_lt_half_iff {p : Params} (hp : p.Admissible) :
    treatedEndemic p < untreatedEndemic p / 2 ↔ (p.beta - 1) / 2 < p.eta := by
  have hβ : 0 < p.beta := lt_trans zero_lt_one hp.one_lt_beta
  have h2β : (0 : ℝ) < p.beta * 2 := by positivity
  rw [treatedEndemic, untreatedEndemic,
    show (1 : ℝ) - (1 + p.eta) / p.beta = (p.beta - 1 - p.eta) / p.beta by
      field_simp
      ring,
    show (1 : ℝ) - 1 / p.beta = (p.beta - 1) / p.beta by field_simp,
    div_div, div_lt_div_iff₀ hβ h2β]
  constructor <;> intro h <;> nlinarith [h, hβ, hp.eta_pos]

/-- **The unsaturated burden is concave in the budget share.** For every real `c` and every
`N ≥ 0`, the function `x ↦ ½ N (C₀ + √(C₀² - c x))` is concave on the set where the discriminant
is nonnegative. No optimization conclusion is proved here.

Derived here: this follows from concavity of the square root applied to the expression in Eq. (9).
The paper instead analyses the Hessian at the interior critical point.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.2 and Appendix A. -/
theorem concaveOn_unsaturatedEquilibrium {C c N : ℝ} (hN : 0 ≤ N) :
    ConcaveOn ℝ {x : ℝ | 0 ≤ C ^ 2 - c * x} (fun x => N * (C + √(C ^ 2 - c * x)) / 2) := by
  have hmix : ∀ x y a b : ℝ, a + b = 1 →
      C ^ 2 - c * (a * x + b * y) = a * (C ^ 2 - c * x) + b * (C ^ 2 - c * y) := by
    intro x y a b hab
    nlinarith [hab]
  have hconv : Convex ℝ {x : ℝ | 0 ≤ C ^ 2 - c * x} := by
    refine fun x hx y hy a b ha hb hab => ?_
    have hax : 0 ≤ C ^ 2 - c * x := hx
    have hay : 0 ≤ C ^ 2 - c * y := hy
    change 0 ≤ C ^ 2 - c * (a • x + b • y)
    simp only [smul_eq_mul]
    rw [hmix x y a b hab]
    positivity
  refine ⟨hconv, fun x hx y hy a b ha hb hab => ?_⟩
  have hax : 0 ≤ C ^ 2 - c * x := hx
  have hay : 0 ≤ C ^ 2 - c * y := hy
  have hs : a * √(C ^ 2 - c * x) + b * √(C ^ 2 - c * y) ≤ √(C ^ 2 - c * (a * x + b * y)) := by
    by_cases hne : C ^ 2 - c * x = C ^ 2 - c * y
    · have hval : C ^ 2 - c * (a * x + b * y) = C ^ 2 - c * x := by
        rw [hmix x y a b hab, ← hne, ← add_mul, hab, one_mul]
      rw [hval, ← hne, ← add_mul, hab, one_mul]
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab
        subst hab
        simp
      rcases eq_or_lt_of_le hb with rfl | hb'
      · rw [add_zero] at hab
        subst hab
        simp
      have := Real.strictConcaveOn_sqrt.2 (Set.mem_Ici.mpr hax) (Set.mem_Ici.mpr hay) hne ha' hb'
        hab
      simp only [smul_eq_mul] at this
      rw [hmix x y a b hab]
      exact this.le
  simp only [smul_eq_mul]
  have e1 : a * (N * (C + √(C ^ 2 - c * x)) / 2) + b * (N * (C + √(C ^ 2 - c * y)) / 2)
      = N / 2 * ((a + b) * C + (a * √(C ^ 2 - c * x) + b * √(C ^ 2 - c * y))) := by ring
  have e2 : N * (C + √(C ^ 2 - c * (a * x + b * y))) / 2
      = N / 2 * (C + √(C ^ 2 - c * (a * x + b * y))) := by ring
  rw [e1, e2, hab, one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [hs]) (by positivity)

/-- **The quadratic branch is capped by the third row of Table 2.** For admissible parameters and
every `I₀`, `quadraticThresholdBranch p I₀ ≤ β C₀²/(4η)`, the constant threshold the source gives
for `I₀ > C₀/2` in the regime `η > (β - 1)/2`.

Derived here: the bound and its equality case are the vertex of the quadratic; the source states
the two values separately.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.1, Eq. (7), Table 2 and Appendix A, Eq. (36). -/
theorem quadraticThresholdBranch_le {p : Params} (hp : p.Admissible) (I₀ : ℝ) :
    quadraticThresholdBranch p I₀ ≤ p.beta * untreatedEndemic p ^ 2 / (4 * p.eta) := by
  have hβ : 0 < p.beta := lt_trans zero_lt_one hp.one_lt_beta
  have hη := hp.eta_pos
  rw [quadraticThresholdBranch, le_div_iff₀ (by positivity : (0:ℝ) < 4 * p.eta)]
  have hclear : p.beta / p.eta * I₀ * (untreatedEndemic p - I₀) * (4 * p.eta)
      = 4 * p.beta * (I₀ * (untreatedEndemic p - I₀)) := by
    field_simp
  rw [hclear]
  nlinarith [mul_nonneg hβ.le (sq_nonneg (2 * I₀ - untreatedEndemic p))]


/-- For admissible parameters, equality in `quadraticThresholdBranch_le` holds exactly at the vertex
`I₀ = C₀/2`, where for `η > (β - 1)/2` the source's two bistable branches meet.

Derived here, as the vertex of the quadratic.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.1, Eq. (7), Table 2 and Appendix A, Eq. (36). -/
theorem quadraticThresholdBranch_eq_max_iff {p : Params} (hp : p.Admissible) (I₀ : ℝ) :
    quadraticThresholdBranch p I₀ = p.beta * untreatedEndemic p ^ 2 / (4 * p.eta) ↔
      I₀ = untreatedEndemic p / 2 := by
  have hβ : 0 < p.beta := lt_trans zero_lt_one hp.one_lt_beta
  have hη := hp.eta_pos
  rw [quadraticThresholdBranch]
  constructor
  · intro h
    have h' : 4 * p.beta * (I₀ * (untreatedEndemic p - I₀)) = p.beta * untreatedEndemic p ^ 2 := by
      field_simp at h
      nlinarith [h]
    have key : p.beta * (2 * I₀ - untreatedEndemic p) ^ 2 = 0 := by nlinarith [h']
    have hsq : (2 * I₀ - untreatedEndemic p) ^ 2 = 0 := by
      rcases mul_eq_zero.mp key with h0 | h0
      · exact absurd h0 hβ.ne'
      · exact h0
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
    linarith
  · rintro rfl
    field_simp
    ring

/-- **An unconstrained interior critical point of a twice differentiable function with a negative
Hessian diagonal entry is not a local minimum.** This is the matrix fact behind it: a real symmetric
matrix with a negative diagonal entry is not positive semidefinite, since its quadratic form is
negative on the corresponding basis vector.

Derived here: this is a separate sufficient test for failure of positive semidefiniteness. The
paper uses a negative eigenvalue argument in Appendix B. The Hessian of the objective is not
formalized here, so this does not by itself rule the critical point out.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.2 and its matrix of second derivatives. -/
theorem not_posSemidef_of_diag_neg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (hi : M i i < 0) : ¬ M.PosSemidef := fun h => absurd h.diag_nonneg (not_le.mpr hi)

/-- **The printed shares exhaust the budget.** For any `a` and `b` with `∑ b ≠ 0`, the shares
`x⋆ i = a i - b i (∑ a - 1)/∑ b` sum to `1`. That these shares are a critical point of the
objective is not proved here.

Derived here: the source constructs the shares so that they satisfy the budget constraint; this
is that algebraic verification.

Source: C. E. Dangerfield, M. Vyska and C. A. Gilligan, Bulletin of Mathematical Biology 81
(2019) 1731–1759, Sect. 3.2, the interior critical point and its coefficients. -/
theorem sum_interiorCritical {n : ℕ} (a b : Fin n → ℝ) (hb : ∑ j, b j ≠ 0) :
    ∑ i, (a i - b i * ((∑ j, a j) - 1) / ∑ j, b j) = 1 := by
  simp only [div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  ring

end Domains.Biology.Epidemiology.ResourceAllocationSIS
