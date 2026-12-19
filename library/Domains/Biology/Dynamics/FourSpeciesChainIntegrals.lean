/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.FourSpeciesChain
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# First integrals of the four-species chain

On the positive orthant we compute the time derivatives of the three rational observables.
They vanish at zero intrinsic growth. Varying the rates instead gives three independent
variations, proving functional independence even pointwise. A scalar function of these
observables is a first integral when its differential annihilates their velocity.

## References

* [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
  *Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
  (§4.1, Lemma 1, (12), and Table 2)][christodoulidi2026lotka] (not read; unverified)
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.FourSpeciesChain

open MetaMathlibExt (partialDeriv partialDeriv_eq_fderiv_apply)

/-- The three rational observables `I₁, I₂, I₃`, indexed from zero. -/
def integrals (x : State) : Fin 3 → ℝ :=
  ![(x 1 + x 2) / (x 0 * x 3), (x 2 + x 3) * x 0 / x 1, (x 0 + x 1) * x 3 / x 2]

/-- The three logarithmic rates of change, as functions of the log coefficients `y = k r`. -/
def rates (y x : State) : Fin 3 → ℝ :=
  ![(y 2 * x 1 - y 1 * x 2) / (x 1 + x 2), (y 3 * x 2 - y 2 * x 3) / (x 2 + x 3),
    (y 1 * x 0 - y 0 * x 1) / (x 0 + x 1)]

variable {x : ℝ → State} {t : ℝ} {r : State}

/-- Along a solution in the open positive orthant the observables' velocities are their
values multiplied componentwise by `rates (k r)`. This formula is derived here by differentiating
the three quotients and substituting the vector field. -/
theorem hasDerivAt_integrals (hx : HasDerivAt x (field r (x t)) t) (hp : ∀ i, 0 < x t i) :
    HasDerivAt (fun u => integrals (x u)) (rates (k r) (x t) * integrals (x t)) t := by
  have h := hasDerivAt_pi.mp hx
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · convert ((h 1).fun_add (h 2)).div ((h 0).fun_mul (h 3)) (mul_pos h0 h3).ne' using 1
    · rfl
    simp +decide [field, growth, Fin.sum_univ_four, interaction, k, rates, integrals]
    field_simp
    ring
  · convert (((h 2).fun_add (h 3)).fun_mul (h 0)).div (h 1) h1.ne' using 1
    · rfl
    simp +decide [field, growth, Fin.sum_univ_four, interaction, k, rates, integrals]
    field_simp
    ring
  · convert (((h 0).fun_add (h 1)).fun_mul (h 3)).div (h 2) h2.ne' using 1
    · rfl
    simp +decide [field, growth, Fin.sum_univ_four, interaction, k, rates, integrals]
    field_simp
    ring

/-- With zero intrinsic growth all three rational observables have zero derivative along a
solution at every time when all four populations are positive.

Source: [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
*Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
(§4.1, p. 7)][christodoulidi2026lotka] (not read; unverified) -/
theorem zero_growth_integrals (hx : HasDerivAt x (field 0 (x t)) t) (hp : ∀ i, 0 < x t i) :
    HasDerivAt (fun u => integrals (x u)) 0 t := by
  have hr : rates (k 0) (x t) = 0 := by funext i; fin_cases i <;> simp [rates, k]
  simpa only [hr, zero_mul] using hasDerivAt_integrals hx hp

/-- At positive states the zero-growth Hamiltonian is `I₁ I₂ I₃ - I₂ - I₃`. This identity is
derived here by clearing the denominators. It corrects the formula `(I₁ - 1) I₂ I₃` printed
in §4.1; the citation identifies the formula being corrected, not the corrected identity.

Source: [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
*Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
(§4.1, p. 7)][christodoulidi2026lotka] (not read; unverified) -/
theorem energy_zero {p : State} (hp : ∀ i, 0 < p i) :
    energy 0 p = integrals p 0 * integrals p 1 * integrals p 2 - integrals p 1 - integrals p 2 := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  simp [energy, Fin.sum_univ_four, k, integrals]
  field_simp
  ring

private theorem variation {p : State} (hp : ∀ i, 0 < p i) (s : State) (j : Fin 3) :
    fderiv ℝ (fun y => integrals y j) p (field s p) = rates (k s) p j * integrals p j := by
  have hd : DifferentiableAt ℝ (fun y => integrals y j) p := by
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    fin_cases j
    · change DifferentiableAt ℝ (fun y : State => (y 1 + y 2) / (y 0 * y 3)) p
      fun_prop (disch := positivity)
    · change DifferentiableAt ℝ (fun y : State => (y 2 + y 3) * y 0 / y 1) p
      fun_prop (disch := positivity)
    · change DifferentiableAt ℝ (fun y : State => (y 0 + y 1) * y 3 / y 2) p
      fun_prop (disch := positivity)
  let l : ℝ → State := fun u => p + u • field s p
  have h0 : l 0 = p := by simp [l]
  have hl : HasDerivAt l (field s p) 0 := by
    simpa [l] using ((hasDerivAt_id' (0 : ℝ)).smul_const (field s p)).const_add p
  have h := hasDerivAt_pi.mp (hasDerivAt_integrals (r := s) (x := l) (t := 0)
    (by rwa [h0]) (by rwa [h0])) j
  have hd' : HasFDerivAt (fun y => integrals y j) (fderiv ℝ (fun y => integrals y j) p) (l 0) :=
    h0.symm ▸ hd.hasFDerivAt
  rw [h0] at h
  exact (hd'.comp_hasDerivAt 0 hl).unique h

/-- The differentials of the three observables are linearly independent at every positive
state. We derive the pointwise assertion here by testing a putative dependence against the
vector fields for different intrinsic growth rates.

Source: [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
*Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
(§4.1, functional independence)][christodoulidi2026lotka] (not read; unverified) -/
theorem independent {p : State} (hp : ∀ i, 0 < p i) :
    LinearIndependent ℝ (fun j => fderiv ℝ (fun y => integrals y j) p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have eval (s : State) : c 0 * (rates (k s) p 0 * integrals p 0) +
      c 1 * (rates (k s) p 1 * integrals p 1) + c 2 * (rates (k s) p 2 * integrals p 2) = 0 := by
    have h := congrArg (fun f : State →L[ℝ] ℝ => f (field s p)) hc
    simpa only [Fin.sum_univ_three, add_apply, smul_apply, zero_apply, smul_eq_mul,
      variation hp] using h
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have hc2 : c 2 = 0 := by
    simpa [rates, k, integrals, h1.ne', (add_pos h0 h1).ne', h3.ne', h2.ne'] using
      eval ![0, -1, -1, -1]
  have hc1 : c 1 = 0 := by
    simpa [rates, k, integrals, hc2, h2.ne', (add_pos h2 h3).ne', h0.ne', h1.ne'] using
      eval ![1, 1, 1, 0]
  have hc0 : c 0 = 0 := by
    simpa [rates, k, integrals, hc2, hc1, h1.ne', (add_pos h1 h2).ne', h0.ne', h3.ne'] using
      eval ![1, 1, 0, -1]
  intro i
  fin_cases i <;> assumption

/-- **First-integral criterion.** At a positive point of a trajectory, a function `Φ` of the
three observables has zero time derivative if it is differentiable there and its three partial
derivatives weighted by the logarithmic rates and observable values sum to zero.

Source: [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
*Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
(§4.1, Lemma 1, (12))][christodoulidi2026lotka] (not read; unverified) -/
theorem first_integral {Φ : (Fin 3 → ℝ) → ℝ} (hx : HasDerivAt x (field r (x t)) t)
    (hp : ∀ i, 0 < x t i) (hd : DifferentiableAt ℝ Φ (integrals (x t)))
    (he : ∑ j, rates (k r) (x t) j * integrals (x t) j * partialDeriv Φ j (integrals (x t)) = 0) :
    HasDerivAt (fun u => Φ (integrals (x u))) 0 t := by
  have h := hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_integrals hx hp)
  have decomp (v : Fin 3 → ℝ) : v = ∑ i, v i • (Pi.single i 1 : Fin 3 → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  convert h using 1
  · rfl
  rw [decomp (rates (k r) (x t) * integrals (x t)), map_sum]
  simpa only [map_smul, smul_eq_mul, Pi.mul_apply, fun i =>
    partialDeriv_eq_fderiv_apply Φ i (integrals (x t)) hd] using he.symm

/-- On a solution segment where all four populations stay positive, `Φ` of the three
observables is constant if `Φ` is differentiable at their values and the weighted partials
sum to zero throughout the segment. Constancy on the segment is derived here from the
pointwise derivative criterion `first_integral`. -/
theorem first_integral_eq {Φ : (Fin 3 → ℝ) → ℝ} {s : ℝ} (hst : s ≤ t)
    (hx : ∀ u ∈ Set.Icc s t, HasDerivAt x (field r (x u)) u)
    (hp : ∀ u ∈ Set.Icc s t, ∀ i, 0 < x u i)
    (hd : ∀ u ∈ Set.Icc s t, DifferentiableAt ℝ Φ (integrals (x u)))
    (he : ∀ u ∈ Set.Icc s t,
      ∑ j, rates (k r) (x u) j * integrals (x u) j * partialDeriv Φ j (integrals (x u)) = 0) :
    Φ (integrals (x t)) = Φ (integrals (x s)) := by
  have h (u : ℝ) (hu : u ∈ Set.Icc s t) :=
    first_integral (hx u hu) (hp u hu) (hd u hu) (he u hu)
  exact constant_of_has_deriv_right_zero (a := s) (b := t)
    (fun u hu => (h u hu).continuousAt.continuousWithinAt)
    (fun u hu => (h u (Set.Ico_subset_Icc_self hu)).hasDerivWithinAt) t ⟨hst, le_rfl⟩

/-- The four two-parameter cases: zero middle, last or first pair of log coefficients makes
`I₁`, `I₂` or `I₃` respectively a first integral. Opposite coefficients within both pairs give
`I₂ ^ k₁ * I₃ ^ (-k₃)` as a first integral, with real powers on the open positive orthant.

Source: [H. Christodoulidi, T. E. Kouloukas, L. B. Drossos and T. Bountis,
*Integrable and Chaotic 4-Dimensional Lotka–Volterra Models and Population Sustainability*
(§4.1, Table 2, cases A, B1, B2 and D)][christodoulidi2026lotka] (not read; unverified) -/
theorem families (hx : HasDerivAt x (field r (x t)) t) (hp : ∀ i, 0 < x t i) :
    (k r 1 = 0 → k r 2 = 0 → HasDerivAt (fun u => integrals (x u) 0) 0 t) ∧
    (k r 2 = 0 → k r 3 = 0 → HasDerivAt (fun u => integrals (x u) 1) 0 t) ∧
    (k r 0 = 0 → k r 1 = 0 → HasDerivAt (fun u => integrals (x u) 2) 0 t) ∧
    (k r 1 = -k r 0 → k r 3 = -k r 2 → HasDerivAt (fun u =>
      integrals (x u) 1 ^ k r 0 * integrals (x u) 2 ^ (-k r 2)) 0 t) := by
  have h := hasDerivAt_pi.mp (hasDerivAt_integrals hx hp)
  refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
  · simpa [rates, a, b] using h 0
  · simpa [rates, a, b] using h 1
  · simpa [rates, a, b] using h 2
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  have h3 := hp 3
  have u : integrals (x t) 1 ≠ 0 := (div_pos (mul_pos (add_pos h2 h3) h0) h1).ne'
  have v : integrals (x t) 2 ≠ 0 := (div_pos (mul_pos (add_pos h0 h1) h3) h2).ne'
  have hu : rates (k r) (x t) 1 = -k r 2 := by
    simp [rates, b]
    field_simp
    ring
  have hv : rates (k r) (x t) 2 = -k r 0 := by
    simp [rates, a]
    field_simp
    ring
  convert ((h 1).rpow_const (p := k r 0) (.inl u)).fun_mul
    ((h 2).rpow_const (p := -k r 2) (.inl v)) using 1
  simp only [Real.rpow_sub_one u, Real.rpow_sub_one v, Pi.mul_apply, hu, hv]
  field_simp
  ring

end Domains.Biology.Dynamics.FourSpeciesChain
