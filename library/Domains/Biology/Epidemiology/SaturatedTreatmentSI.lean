/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.PlanarStability
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Domains.Biology.Epidemiology.QuadraticEndemicEquilibrium
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The SI model with saturated treatment

Susceptibles $S$ are recruited at rate $A$ and die at rate $d$, transmission is of mass-action
type, infecteds are removed at total rate $\delta$, and a saturating treatment term $bI/(I + b)$
removes infecteds as well. This file defines the parameters of the model, its vector field, the
basic reproduction number, the endemic polynomial and the endemic equilibria. It identifies the
basic reproduction number with the next-generation number $\rho(F V^{-1})$, matches the endemic
equilibria with the positive roots of the endemic polynomial and counts them, and classifies the
linearizations at the disease-free and the endemic equilibria.
-/

public section

namespace Domains.Biology.Epidemiology.SaturatedTreatmentSI

open MathlibExt.Biology.Dynamics.PlanarStability
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

-- The counts reuse `Domains.Biology.QuadraticEndemicEquilibrium.endemic_equilibrium_classification`
-- and the linearizations `MathlibExt.Biology.Dynamics.PlanarStability.linearType`.

/-- **Parameters of the SI model with saturated treatment.** The natural death rate $d$, the
transmission rate $\beta$, the total removal rate $\delta$ of infecteds and the treatment capacity
parameter $b$, all positive. The page assumes $d, \beta, b > 0$, and its
$\delta = d + \alpha + n$, with disease mortality $\alpha$ and natural recovery $n$, is positive
for $\alpha, n \ge 0$. The recruitment rate $A$ is a separate argument of the definitions below.

Source: as defined on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
structure Params where
  /-- The natural death rate $d$. -/
  d : ℝ
  /-- The transmission rate $\beta$. -/
  β : ℝ
  /-- The total removal rate $\delta$ of infecteds. -/
  δ : ℝ
  /-- The treatment capacity parameter $b$. -/
  b : ℝ
  d_pos : 0 < d
  β_pos : 0 < β
  δ_pos : 0 < δ
  b_pos : 0 < b

/-- **Vector field of the SI model with saturated treatment.** For parameters $(d, \beta, \delta,
b)$ of the model and a recruitment rate $A$, at a state $q = (S, I)$ the model has the vector field

$$
\dot S = A - d S - \beta I S, \qquad \dot I = \beta I S - \delta I - \frac{b I}{I + b}.
$$

The value $0$ of the treatment quotient at $I = -b$, outside the region $I \ge 0$ of the model, is
introduced here. The definition does not require the page's assumption that $A > 0$.

Source: as defined on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
noncomputable def field (p : Params) (A : ℝ) (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![A - p.d * q 0 - p.β * q 1 * q 0, p.β * q 1 * q 0 - p.δ * q 1 - p.b * q 1 / (q 1 + p.b)]

/-- **Basic reproduction number of the SI model with saturated treatment.** For parameters
$(d, \beta, \delta, b)$ of the model and a recruitment rate $A$,

$$
R_0 = \frac{\beta A}{d (\delta + 1)}.
$$

The definition does not require the page's assumption that $A > 0$.

Source: as defined on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
noncomputable def reproductionNumber (p : Params) (A : ℝ) : ℝ :=
  p.β * A / (p.d * (p.δ + 1))

/-- **Endemic polynomial of the SI model with saturated treatment.** For parameters
$(d, \beta, \delta, b)$ of the model, a recruitment rate $A$ and a number $I$ of infecteds,

$$
P(I) = \delta I^2 + \Big(b (\delta + 1) + \frac{\delta d}{\beta} - A\Big) I +
  \frac{b d (\delta + 1)}{\beta} (1 - R_0).
$$

Source: as defined on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
noncomputable def endemicPoly (p : Params) (A I : ℝ) : ℝ :=
  p.δ * I ^ 2 + (p.b * (p.δ + 1) + p.δ * p.d / p.β - A) * I +
    p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A)

/-- **Endemic equilibria of the SI model with saturated treatment.** For parameters of the model
and a recruitment rate $A$, the equilibria $q = (S^*, I^*)$ of the vector field with $I^* > 0$.

Source: as defined on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
def endemicSet (p : Params) (A : ℝ) : Set (Fin 2 → ℝ) :=
  {q | field p A q = 0 ∧ 0 < q 1}

-- The components of the field, for use outside this module.
theorem field_apply_zero (p : Params) (A : ℝ) (q : Fin 2 → ℝ) :
    field p A q 0 = A - p.d * q 0 - p.β * q 1 * q 0 := by
  simp [field]

theorem field_apply_one (p : Params) (A : ℝ) (q : Fin 2 → ℝ) :
    field p A q 1 = p.β * q 1 * q 0 - p.δ * q 1 - p.b * q 1 / (q 1 + p.b) := by
  simp [field]

-- The basic reproduction number and the endemic polynomial, for use outside this module.
theorem reproductionNumber_eq (p : Params) (A : ℝ) :
    reproductionNumber p A = p.β * A / (p.d * (p.δ + 1)) := by
  rw [reproductionNumber]

theorem endemicPoly_eq (p : Params) (A I : ℝ) :
    endemicPoly p A I = p.δ * I ^ 2 + (p.b * (p.δ + 1) + p.δ * p.d / p.β - A) * I +
      p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A) := by
  rw [endemicPoly]

-- Membership in the endemic set, for use outside this module.
theorem mem_endemicSet {p : Params} {A : ℝ} {q : Fin 2 → ℝ} :
    q ∈ endemicSet p A ↔ field p A q = 0 ∧ 0 < q 1 :=
  Iff.rfl

-- The constant term of the endemic polynomial is `b (A₀ - A)`, where `A₀ = d (δ + 1) / β` is the
-- recruitment with `R₀ = 1`, for use outside this module.
theorem endemicPoly_eq_sub (p : Params) (A I : ℝ) :
    endemicPoly p A I = p.δ * I ^ 2 + (p.b * (p.δ + 1) + p.δ * p.d / p.β - A) * I +
      p.b * (p.d * (p.δ + 1) / p.β - A) := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ1 : p.δ + 1 ≠ 0 := by linarith [p.δ_pos]
  unfold endemicPoly reproductionNumber
  field_simp

-- `R₀ = A / A₀`, where `A₀ = d (δ + 1) / β` is the recruitment with `R₀ = 1`, for use outside this
-- module.
theorem reproductionNumber_mul (p : Params) (A : ℝ) :
    reproductionNumber p A * (p.d * (p.δ + 1) / p.β) = A := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ1 : p.δ + 1 ≠ 0 := by linarith [p.δ_pos]
  unfold reproductionNumber
  field_simp

/-- The state `(A / d, 0)` is an equilibrium. -/
private theorem field_diseaseFree (p : Params) (A : ℝ) : field p A ![A / p.d, 0] = 0 := by
  have hd := p.d_pos
  funext i
  fin_cases i
  · change field p A ![A / p.d, 0] 0 = 0
    rw [field_apply_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, sub_zero]
    field_simp
    ring
  · change field p A ![A / p.d, 0] 1 = 0
    rw [field_apply_one]
    simp

/-- **Next-generation form of $R_0$ for the SI model with saturated treatment.** The treatment term
has derivative $1$ at $I = 0$, so near the disease-free equilibrium $E_0 = (A/d, 0)$ infecteds are
removed at the linear rate $\delta + 1$. For $A \ge 0$, the basic reproduction number is the
next-generation number of the $1 \times 1$ matrices $F = (\beta A / d)$, the rate of new infections
caused by one infected in the disease-free population, and $V = (\delta + 1)$:

$$
\rho(F V^{-1}) = \frac{\beta A}{d (\delta + 1)} = R_0.
$$

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem reproductionNumber_eq_R0 (p : Params) {A : ℝ} (hA : 0 ≤ A) :
    HasDerivAt (fun I => p.b * I / (I + p.b)) 1 0 ∧
      R0 ((p.β * A / p.d) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((p.δ + 1) • 1) =
        reproductionNumber p A := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ := p.δ_pos
  have hb := p.b_pos
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id (0 : ℝ)).const_mul p.b).div ((hasDerivAt_id (0 : ℝ)).add_const p.b)
      (by simpa using hb.ne')
    convert h using 1
    · funext I
      simp
    · simp only [id_eq, zero_add, mul_zero, sub_zero, mul_one]
      field_simp
  · rw [R0_smul_one_of_nonneg (by positivity) (by linarith), reproductionNumber]
    field_simp

/-- **Endemic equilibria and the endemic polynomial.** For parameters of the model and a
recruitment rate $A$, a state $q = (S, I)$ with $I > 0$ is an equilibrium of the model iff $I$ is a
root of the endemic polynomial $P$ and

$$
S = \frac{1}{\beta} \Big(\delta + \frac{b}{I + b}\Big).
$$

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem field_eq_zero_iff (p : Params) (A : ℝ) {q : Fin 2 → ℝ} (hq : 0 < q 1) :
    field p A q = 0 ↔ endemicPoly p A (q 1) = 0 ∧ q 0 = (p.δ + p.b / (q 1 + p.b)) / p.β := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ1 : p.δ + 1 ≠ 0 := by linarith [p.δ_pos]
  have hI : q 1 ≠ 0 := hq.ne'
  have hIb : q 1 + p.b ≠ 0 := (add_pos hq p.b_pos).ne'
  have h1 : field p A q 1 = q 1 * (p.β * q 0 - (p.δ + p.b / (q 1 + p.b))) := by
    rw [field_apply_one]
    field_simp
    ring
  have h0 (hS : q 0 = (p.δ + p.b / (q 1 + p.b)) / p.β) :
      field p A q 0 = -endemicPoly p A (q 1) / (q 1 + p.b) := by
    rw [field_apply_zero, endemicPoly, reproductionNumber, hS]
    field_simp
    ring
  constructor
  · intro h
    have hS : q 0 = (p.δ + p.b / (q 1 + p.b)) / p.β := by
      have h1' := congrFun h 1
      rw [h1, Pi.zero_apply, mul_eq_zero] at h1'
      rcases h1' with h1' | h1'
      · exact absurd h1' hI
      · rw [eq_div_iff hβ.ne']
        linarith
    refine ⟨?_, hS⟩
    have h0' := congrFun h 0
    rw [h0 hS, Pi.zero_apply, div_eq_zero_iff, neg_eq_zero] at h0'
    exact h0'.resolve_right hIb
  · rintro ⟨hP, hS⟩
    funext i
    fin_cases i
    · simp [h0 hS, hP]
    · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
      rw [h1, hS]
      field_simp
      ring

/-- **Number of endemic equilibria of the SI model with saturated treatment.** For parameters of
the model and a recruitment rate $A \ge 0$, write $c_1 = b(\delta + 1) + \delta d / \beta - A$ and
$c_0 = (b d (\delta + 1) / \beta)(1 - R_0)$ for the coefficients of the endemic polynomial
$P(I) = \delta I^2 + c_1 I + c_0$. Then:

1. if $R_0 > 1$ there is exactly one endemic equilibrium;
2. if $R_0 < \delta / (\delta + 1)$ there is none;
3. if $R_0 < 1$ and $b \ge d / (\beta (\delta + 1))$ there is none;
4. if $R_0 < 1$, $c_1 < 0$ and $c_1^2 - 4 \delta c_0 > 0$ there are exactly two.

The third statement does not require the page's assumption that $R_0 > \delta / (\delta + 1)$.
The fourth statement is derived here.

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem endemic_count (p : Params) {A : ℝ} (hA : 0 ≤ A) :
    (1 < reproductionNumber p A → (endemicSet p A).encard = 1) ∧
    (reproductionNumber p A < p.δ / (p.δ + 1) → (endemicSet p A).encard = 0) ∧
    (reproductionNumber p A < 1 → p.d / (p.β * (p.δ + 1)) ≤ p.b →
      (endemicSet p A).encard = 0) ∧
    (reproductionNumber p A < 1 → p.b * (p.δ + 1) + p.δ * p.d / p.β - A < 0 →
      0 < discrim p.δ (p.b * (p.δ + 1) + p.δ * p.d / p.β - A)
        (p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A)) →
      (endemicSet p A).encard = 2) := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ := p.δ_pos
  have hb := p.b_pos
  have hR := (reproductionNumber_eq_R0 p hA).2
  have hK : 0 < p.b * p.d * (p.δ + 1) / p.β := by positivity
  have hquad : ∀ e : Fin 2 → ℝ, field p A e = 0 → 0 < e 1 →
      p.δ * e 1 ^ 2 + (p.b * (p.δ + 1) + p.δ * p.d / p.β - A) * e 1 +
        p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A) = 0 := fun e he hpos =>
    ((field_eq_zero_iff p A hpos).1 he).1
  have hinj : ∀ e e' : Fin 2 → ℝ, field p A e = 0 → 0 < e 1 →
      field p A e' = 0 → 0 < e' 1 → e 1 = e' 1 → e = e' := by
    intro e e' he hpos he' hpos' h
    have hS := ((field_eq_zero_iff p A hpos).1 he).2
    have hS' := ((field_eq_zero_iff p A hpos').1 he').2
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [hS, hS', h]
    · exact h
  have hsurj : ∀ x : ℝ, 0 < x →
      p.δ * x ^ 2 + (p.b * (p.δ + 1) + p.δ * p.d / p.β - A) * x +
        p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A) = 0 →
      ∃ e : Fin 2 → ℝ, field p A e = 0 ∧ e 1 = x := by
    intro x hx hP
    refine ⟨![(p.δ + p.b / (x + p.b)) / p.β, x], ?_, by simp⟩
    exact (field_eq_zero_iff p A (by simpa using hx)).2 ⟨by simpa [endemicPoly] using hP, by simp⟩
  have hcls := Domains.Biology.QuadraticEndemicEquilibrium.endemic_equilibrium_classification
    ((p.β * A / p.d) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ((p.δ + 1) • 1)
    (fun e : Fin 2 → ℝ => field p A e = 0) (fun e => e 1) ![A / p.d, 0]
    ⟨field_diseaseFree p A, by simp⟩ p.δ (p.b * (p.δ + 1) + p.δ * p.d / p.β - A)
    (p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A)) hδ
    (by rw [hR]; constructor <;> intro h <;> nlinarith)
    (by rw [hR, mul_eq_zero, sub_eq_zero]; simp [hK.ne', eq_comm])
    (by rw [hR]; constructor <;> intro h <;> nlinarith)
    hquad hinj hsurj
  simp only [hR] at hcls
  obtain ⟨h1, -, h3, -, h5, -, -⟩ := hcls
  have hA₀ := reproductionNumber_mul p A
  have hδlt : p.δ / (p.δ + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨h1, fun h => h5 ⟨?_, (h.trans hδlt).le⟩, fun h hbd => h5 ⟨?_, h.le⟩,
    fun h hc hΔ => (h3 ⟨h, hc, hΔ⟩).1⟩
  · -- `R₀ < δ / (δ + 1)` gives `A < δ d / β`
    have hlt : reproductionNumber p A * (p.d * (p.δ + 1) / p.β) <
        p.δ / (p.δ + 1) * (p.d * (p.δ + 1) / p.β) := mul_lt_mul_of_pos_right h (by positivity)
    have he : p.δ / (p.δ + 1) * (p.d * (p.δ + 1) / p.β) = p.δ * p.d / p.β := by field_simp
    rw [hA₀, he] at hlt
    nlinarith [mul_pos hb (show (0 : ℝ) < p.δ + 1 by linarith)]
  · -- `R₀ < 1` gives `A < d (δ + 1) / β`, and the bound on `b` gives `d / β ≤ b (δ + 1)`
    have hlt : reproductionNumber p A * (p.d * (p.δ + 1) / p.β) < 1 * (p.d * (p.δ + 1) / p.β) :=
      mul_lt_mul_of_pos_right h (by positivity)
    rw [hA₀, one_mul] at hlt
    have hsplit : p.δ * p.d / p.β + p.d / p.β = p.d * (p.δ + 1) / p.β := by ring
    have hdb : p.d / p.β ≤ p.b * (p.δ + 1) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < p.β * (p.δ + 1))).1 hbd
      rw [div_le_iff₀ hβ]
      linarith
    linarith

/-- **Two endemic equilibria below the threshold.** For parameters of the model with
$b < d / (\beta (\delta + 1))$, let the recruitment $A$ vary. There is $\varepsilon > 0$ such that
the model has exactly two endemic equilibria whenever $1 - \varepsilon < R_0 < 1$. Letting the
recruitment $A$ vary is introduced here.

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem endemic_two_near_threshold (p : Params) (hbw : p.b < p.d / (p.β * (p.δ + 1))) :
    ∃ ε > 0, ∀ A, 1 - ε < reproductionNumber p A → reproductionNumber p A < 1 →
      (endemicSet p A).encard = 2 := by
  have hd := p.d_pos
  have hβ := p.β_pos
  have hδ := p.δ_pos
  have hb := p.b_pos
  set A₀ := p.d * (p.δ + 1) / p.β with hA₀def
  set κ := p.d / p.β - p.b * (p.δ + 1) with hκdef
  have hA₀ : 0 < A₀ := by positivity
  have hκ : 0 < κ := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < p.β * (p.δ + 1))).1 hbw
    rw [hκdef, sub_pos, lt_div_iff₀ hβ]
    linarith
  set ε := min (1 / 2) (min (κ / (2 * A₀)) (κ ^ 2 / (32 * p.δ * p.b * A₀))) with hεdef
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun A hlo hhi => ?_⟩
  have hmul : reproductionNumber p A * A₀ = A := reproductionNumber_mul p A
  set t := A₀ - A with htdef
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε * (2 * A₀) ≤ κ :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hε3 : ε * (32 * p.δ * p.b * A₀) ≤ κ ^ 2 :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  -- `t = A₀ (1 - R₀) ∈ (0, ε A₀)`
  have ht : t = A₀ * (1 - reproductionNumber p A) := by
    rw [htdef]
    linear_combination hmul
  have ht0 : 0 < t := by rw [ht]; exact mul_pos hA₀ (by linarith)
  have htε : t < ε * A₀ := by rw [ht]; nlinarith
  have hA : 0 ≤ A := by
    have : 0 < reproductionNumber p A := by linarith
    rw [← hmul]; positivity
  have hc₁ : p.b * (p.δ + 1) + p.δ * p.d / p.β - A = t - κ := by
    rw [htdef, hκdef, hA₀def]; ring
  have hc₀ : p.b * p.d * (p.δ + 1) / p.β * (1 - reproductionNumber p A) = p.b * t := by
    rw [ht, hA₀def]; ring
  refine (endemic_count p hA).2.2.2 hhi (by rw [hc₁]; linarith) ?_
  rw [hc₁, hc₀, discrim]
  have h4 : 4 * p.δ * (p.b * t) < κ ^ 2 / 8 := by
    have : p.δ * p.b * t < p.δ * p.b * (ε * A₀) := mul_lt_mul_of_pos_left htε (by positivity)
    linarith
  nlinarith

/-- **Linearization of the SI model with saturated treatment.** For parameters of the model and a
recruitment rate $A$, the vector field is differentiable at every state $q = (S, I)$ with
$I + b \ne 0$, with Jacobian matrix

$$
J = \begin{pmatrix} -d - \beta I & -\beta S \\
  \beta I & \beta S - \delta - \frac{b^2}{(I + b)^2} \end{pmatrix}.
$$

Source: derived here, for the linearizations that the repository page [Backward and Hopf
bifurcations in the SI model with saturated
treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md)
uses, which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem hasFDerivAt_field (p : Params) (A : ℝ) {q : Fin 2 → ℝ} (hq : q 1 + p.b ≠ 0) :
    HasFDerivAt (field p A) (LinearMap.toContinuousLinearMap (Matrix.toLin'
      !![-p.d - p.β * q 1, -(p.β * q 0);
        p.β * q 1, p.β * q 0 - p.δ - p.b ^ 2 / (q 1 + p.b) ^ 2])) q := by
  have hS := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) q
  have hI := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) q
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hq).comp q (hI.add_const p.b)
  have hT := ((hI.const_mul p.b).mul hinv).congr_of_eventuallyEq
    (f₁ := fun y => p.b * y 1 / (y 1 + p.b))
    (Filter.Eventually.of_forall fun y => by
      simp only [Pi.mul_apply, Function.comp_apply, div_eq_mul_inv])
  have hs2 : (q 1 + p.b) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun y => field p A y 0) _ q
    simp only [field_apply_zero]
    convert ((hasFDerivAt_const A q).sub (hS.const_mul p.d)).sub ((hI.const_mul p.β).mul hS)
      using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    ring
  · change HasFDerivAt (fun y => field p A y 1) _ q
    simp only [field_apply_one]
    convert (((hI.const_mul p.β).mul hS).sub (hI.const_mul p.δ)).sub hT using 1
    ext v
    simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    field_simp
    ring

/-- **The disease-free equilibrium of the SI model with saturated treatment.** For parameters of
the model and a recruitment rate $A$, the state $E_0 = (A/d, 0)$ is an equilibrium, where the
vector field is differentiable with Jacobian matrix

$$
J = \begin{pmatrix} -d & -\beta A / d \\ 0 & \beta A / d - \delta - 1 \end{pmatrix},
$$

whose eigenvalues are $-d$ and $(\delta + 1)(R_0 - 1)$. So $E_0$ is a stable node if $R_0 < 1$
and a saddle if $R_0 > 1$, in the trace–determinant classification of the linearization.

Source: as stated on the repository page [Backward and Hopf bifurcations in the SI model with
saturated treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem linearization_diseaseFree (p : Params) (A : ℝ) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-p.d, -(p.β * (A / p.d)); 0, p.β * (A / p.d) - p.δ - 1]
    field p A ![A / p.d, 0] = 0 ∧
      HasFDerivAt (field p A) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) ![A / p.d, 0] ∧
      (reproductionNumber p A < 1 → linearType J.trace J.det = .stableNode) ∧
      (1 < reproductionNumber p A → linearType J.trace J.det = .saddle) := by
  intro J
  have hd := p.d_pos
  have hb := p.b_pos
  have hδ1 : 0 < p.δ + 1 := by linarith [p.δ_pos]
  have h11 : p.β * (A / p.d) - p.δ - 1 = (p.δ + 1) * (reproductionNumber p A - 1) := by
    rw [reproductionNumber]
    field_simp
    ring
  have htri := linearType_of_triangular (M := J) (Or.inr (by simp [J]))
  refine ⟨field_diseaseFree p A, ?_, fun h => htri.1 (by simp [J]; linarith) ?_,
    fun h => htri.2.2.1 ?_⟩
  · convert hasFDerivAt_field p A (q := ![A / p.d, 0]) (by simpa using hb.ne') using 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J]
    field_simp
  · simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    rw [h11]
    exact mul_neg_of_pos_of_neg hδ1 (by linarith)
  · simp only [J, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [h11]
    exact mul_neg_of_neg_of_pos (by linarith) (mul_pos hδ1 (by linarith))

/-- **Linearization at an endemic equilibrium.** For parameters of the model and a recruitment rate
$A$, let $q = (S^*, I^*)$ be an endemic equilibrium. The Jacobian matrix $J$ of the vector field at
$q$ has

$$
\operatorname{tr} J = -d - \beta I^* + \frac{b I^*}{(I^* + b)^2}, \qquad
\det J = \frac{\beta I^* P'(I^*)}{I^* + b},
$$

where $P'(I) = 2 \delta I + b(\delta + 1) + \delta d / \beta - A$ is the derivative of the endemic
polynomial. If $P'(I^*) < 0$ the equilibrium is a saddle. If $d \ge 1/4$, then
$\operatorname{tr} J < 0$, and if moreover $P'(I^*) > 0$ the equilibrium is a stable node or a
stable focus, in the trace–determinant classification of the linearization.

Source: derived here, for the endemic equilibria of the model on the repository page [Backward and
Hopf bifurcations in the SI model with saturated
treatment](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/deterministic-compartmental-models/sir-model-with-saturated-treatment/backward-and-hopf-bifurcations-in-the-si-model-with-saturated-treatment.md),
which credits [Arash Roostaei, Hadi Barzegar and Fakhteh Ghanbarnejad, *Emergence of Hopf
bifurcation in an extended SIR dynamic* (system (SIHR), Theorems 3.1–3.3, Corollary 3.1, Theorems
4.1, 5.1–5.3)][roostaei2021emergence] (not read; unverified). -/
theorem linearization_endemic (p : Params) {A : ℝ} {q : Fin 2 → ℝ} (hq : q ∈ endemicSet p A) :
    let J : Matrix (Fin 2) (Fin 2) ℝ :=
      !![-p.d - p.β * q 1, -(p.β * q 0); p.β * q 1, p.β * q 0 - p.δ - p.b ^ 2 / (q 1 + p.b) ^ 2]
    let P' := 2 * p.δ * q 1 + (p.b * (p.δ + 1) + p.δ * p.d / p.β - A)
    HasFDerivAt (field p A) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) q ∧
      J.trace = -p.d - p.β * q 1 + p.b * q 1 / (q 1 + p.b) ^ 2 ∧
      J.det = p.β * q 1 * P' / (q 1 + p.b) ∧
      (P' < 0 → linearType J.trace J.det = .saddle) ∧
      (1 / 4 ≤ p.d → J.trace < 0) ∧
      (1 / 4 ≤ p.d → 0 < P' →
        linearType J.trace J.det = .stableNode ∨ linearType J.trace J.det = .stableFocus) := by
  intro J P'
  have hd := p.d_pos
  have hβ := p.β_pos
  have hb := p.b_pos
  obtain ⟨hfq, hI⟩ := hq
  have hIb : 0 < q 1 + p.b := add_pos hI hb
  obtain ⟨hP, hS⟩ := (field_eq_zero_iff p A hI).1 hfq
  rw [endemicPoly_eq_sub] at hP
  have htr : J.trace = -p.d - p.β * q 1 + p.b * q 1 / (q 1 + p.b) ^ 2 := by
    simp only [J, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hS]
    field_simp
    ring
  have hdet : J.det = p.β * q 1 * P' / (q 1 + p.b) := by
    have key : J.det - p.β * q 1 * P' / (q 1 + p.b) = -(p.β * q 1) * (p.δ * q 1 ^ 2 +
        (p.b * (p.δ + 1) + p.δ * p.d / p.β - A) * q 1 + p.b * (p.d * (p.δ + 1) / p.β - A)) /
          (q 1 + p.b) ^ 2 := by
      simp only [J, P', Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [hS]
      field_simp
      ring
    rw [hP, mul_zero, zero_div, sub_eq_zero] at key
    exact key
  have hpeak : p.b * q 1 / (q 1 + p.b) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q 1 - p.b)]
  have htrneg (hd4 : 1 / 4 ≤ p.d) : J.trace < 0 := by
    rw [htr]
    nlinarith [mul_pos hβ hI]
  refine ⟨hasFDerivAt_field p A hIb.ne', htr, hdet, fun h => ?_, htrneg, fun hd4 h => ?_⟩
  · rw [linearType_eq_saddle_iff, hdet]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hβ hI) h) hIb
  · rw [← isLinearlyStable_iff_linearType, isLinearlyStable_iff, hdet]
    exact ⟨htrneg hd4, div_pos (mul_pos (mul_pos hβ hI) h) hIb⟩

end Domains.Biology.Epidemiology.SaturatedTreatmentSI
