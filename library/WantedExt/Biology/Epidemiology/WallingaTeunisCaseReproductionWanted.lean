/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Wallinga–Teunis case reproduction number

In the method of Wallinga and Teunis, as Gostic et al. present it, a line list holds cases
`i = 1, …, n` with infection or symptom-onset times `t i`, and `w` is the generation-interval
density, supported on `(0, ∞)`. For `Z i = ∑_{k ≠ i} w(t i - t k) > 0` and `j ≠ i`, the relative
likelihood that case `j` infected case `i` is `p_ij = w(t i - t j) / Z i`, so `infectorWeight` is
`Z`, `infectorProb` is `p`, `indivReproduction` is the individual reproduction number
`R j = ∑_{i ≠ j, Z i > 0} p_ij`, and `caseReproduction` is its average over the cases sharing an
onset time. The population counterpart of the last one, `caseReproductionOfInst`, is the forward
average `R^case(t) = ∫₀^∞ R^inst(t + s) w(s) ds` of the instantaneous reproduction number against
the generation interval when that product is integrable. The distribution function, mean and
variance of the generation interval are `intervalCDF`, `intervalMean` and `intervalVar`; the mean
needs `s w(s)` to be integrable on `(0, ∞)`, the variance both `s w(s)` and `(s - T̄)² w(s)`.
Where the product is not integrable the Lean integral is `0` and has none of these readings: the
density `1 / (1 + s)²` has infinite mean.

## Main statements

* `sum_infectorProb_eq_one_and_sum_indivReproduction`: part 1 of the page, conservation — the
  weights of a case with a possible infector sum to one, so the individual reproduction
  numbers sum to the number of such cases, at most `n`.
* `infectorProb_ne_zero_imp_lt`: part 2, forward dependence — a case can only be attributed to
  an earlier one.
* `caseReproductionOfInst_of_jump`: part 4, the leading indicator at a jump of the
  instantaneous reproduction number.
* `caseReproductionOfInst_of_affine_and_error`: part 5, the mean-shift rule and its error
  bound `M·Var(w)/2` for a twice differentiable instantaneous reproduction number.

Part 3 of the page, the posterior interpretation, is the Bayes normalisation that
`infectorProb` already is for `Z i > 0` and a candidate `j ≠ i`: with candidate infectors
equally likely a priori and the time of case `i` having density `w(· - t j)` under infector
`j`, the posterior weight of such a `j` is the likelihood over the sum of the likelihoods,
which is `infectorProb` by definition. For `Z i = 0`, as for a single case, no posterior
normalisation exists. Part 2's closing remark on the downward bias of a right-truncated line
list describes an estimate's behaviour rather than stating an identity, and is not formalised
here.

Sources: K. M. Gostic, L. McGough, E. B. Baskerville, S. Abbott, K. Joshi, C. Tedijanto et
al., "Practical considerations for measuring the effective reproductive number, Rt", PLoS
Computational Biology 16 (2020), e1008409, Eqs. (1)-(6),
https://doi.org/10.1371/journal.pcbi.1008409; J. Wallinga and P. Teunis, "Different epidemic
curves for severe acute respiratory syndrome reveal similar impacts of control measures",
American Journal of Epidemiology 160 (2004), 509-516, https://doi.org/10.1093/aje/kwh255.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.WallingaTeunisCaseReproductionWanted

open MeasureTheory Set

variable {n : ℕ}

/-- `Z i = ∑_{k ≠ i} w(t i - t k)`, the total weight of the candidate infectors of case `i`. -/
noncomputable def infectorWeight (t : Fin n → ℝ) (w : ℝ → ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, w (t i - t k)

/-- `p_ij = w(t i - t j) / Z i`; for `j ≠ i` and `Z i > 0` this is the relative likelihood that case
`j` infected case `i`. -/
noncomputable def infectorProb (t : Fin n → ℝ) (w : ℝ → ℝ) (i j : Fin n) : ℝ :=
  w (t i - t j) / infectorWeight t w i

/-- The individual reproduction number `R j = ∑_{i ≠ j, Z i > 0} p_ij` of case `j`. -/
noncomputable def indivReproduction (t : Fin n → ℝ) (w : ℝ → ℝ) (j : Fin n) : ℝ :=
  ∑ i ∈ {i ∈ Finset.univ.erase j | 0 < infectorWeight t w i}, infectorProb t w i j

open scoped Classical in
/-- The case reproduction number at time `τ`: the average of the individual reproduction
numbers over the cases with that onset time, and `0` when there is none. -/
noncomputable def caseReproduction (t : Fin n → ℝ) (w : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (∑ j ∈ {j : Fin n | t j = τ}, indivReproduction t w j) /
    ({j : Fin n | t j = τ} : Finset (Fin n)).card

/-- The population case reproduction number `R^case(t) = ∫₀^∞ R^inst(t + s) w(s) ds`, the
forward average of the instantaneous reproduction number against the generation interval when
`s ↦ R^inst(t + s) w(s)` is integrable on `(0, ∞)`; the value is `0` when it is not. -/
noncomputable def caseReproductionOfInst (Rinst w : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), Rinst (τ + s) * w s

/-- The distribution function `W(x) = ∫₀ˣ w` of the generation interval. -/
noncomputable def intervalCDF (w : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in Ioc (0 : ℝ) x, w s

/-- The mean `T̄ = ∫₀^∞ s w(s) ds` of the generation interval when `s w(s)` is integrable on
`(0, ∞)`; the value is `0` when it is not. -/
noncomputable def intervalMean (w : ℝ → ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s * w s

/-- The variance `∫₀^∞ (s - T̄)² w(s) ds` of the generation interval when `s w(s)` and
`(s - T̄)² w(s)` are integrable on `(0, ∞)`; the value is `0` when the second is not. -/
noncomputable def intervalVar (w : ℝ → ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), (s - intervalMean w) ^ 2 * w s

/-- **Conservation of the attributed cases** (the page's part 1). For a line list `t` and a
generation-interval density `w`, the weights of a case `i` whose candidate infectors carry a
positive total weight sum to one, and therefore the individual reproduction numbers sum to the
number of such cases, which is at most the number of cases.

Source: Gostic et al. (2020), Eqs. (1)-(3), after Wallinga and Teunis (2004). -/
theorem_wanted sum_infectorProb_eq_one_and_sum_indivReproduction (t : Fin n → ℝ) (w : ℝ → ℝ) :
    (∀ i : Fin n, 0 < infectorWeight t w i →
        ∑ j ∈ Finset.univ.erase i, infectorProb t w i j = 1) ∧
      ∑ j : Fin n, indivReproduction t w j =
          ({i : Fin n | 0 < infectorWeight t w i} : Finset (Fin n)).card ∧
        ({i : Fin n | 0 < infectorWeight t w i} : Finset (Fin n)).card ≤ n

/-- **Forward dependence** (the page's part 2). Since the generation-interval density vanishes
off `(0, ∞)`, a case is attributed only to cases earlier than itself: a nonzero weight
`p_ij` forces `t j < t i`.

Source: Gostic et al. (2020), Eq. (1), after Wallinga and Teunis (2004). -/
theorem_wanted infectorProb_ne_zero_imp_lt (t : Fin n → ℝ) (w : ℝ → ℝ)
    (hw : ∀ x ≤ 0, w x = 0) (i j : Fin n) (hij : infectorProb t w i j ≠ 0) : t j < t i

/-- **The case reproduction number is a leading indicator** (the page's part 4). Let `w` be a
generation-interval density: nonnegative, vanishing off `(0, ∞)`, integrable on `(0, ∞)` and
of total mass one there. If the instantaneous reproduction number jumps from `R₁` to `R₂` at
time `t₀`, then at every earlier time `τ` the case reproduction number is
`R₁ W(t₀ - τ) + R₂ (1 - W(t₀ - τ))`, which differs from `R₁` precisely when `R₂ ≠ R₁` and
`W(t₀ - τ) < 1`.

Source: Gostic et al. (2020), Eqs. (5)-(6) and Figure 1. -/
theorem_wanted caseReproductionOfInst_of_jump (w : ℝ → ℝ) (hw₀ : ∀ x ≤ 0, w x = 0)
    (hwnn : ∀ x, 0 ≤ w x) (hwint : IntegrableOn w (Ioi 0))
    (hwmass : ∫ s in Ioi (0 : ℝ), w s = 1) (R₁ R₂ t₀ : ℝ) (Rinst : ℝ → ℝ)
    (hR : ∀ x, Rinst x = if x < t₀ then R₁ else R₂) (τ : ℝ) (hτ : τ < t₀) :
    caseReproductionOfInst Rinst w τ =
      R₁ * intervalCDF w (t₀ - τ) + R₂ * (1 - intervalCDF w (t₀ - τ))

/-- **The mean-shift rule and its error** (the page's part 5). Let `w` be a
generation-interval density as above, with an integrable first moment and second central
moment. If the instantaneous reproduction number is affine from `τ` on, the case reproduction
number at `τ` is its value a mean generation interval later; and if it is twice differentiable
with second derivative bounded by `M`, that rule errs by at most `M Var(w)/2`.

Source: Gostic et al. (2020), Eq. (6) and its discussion. -/
theorem_wanted caseReproductionOfInst_of_affine_and_error (w : ℝ → ℝ) (hw₀ : ∀ x ≤ 0, w x = 0)
    (hwnn : ∀ x, 0 ≤ w x) (hwint : IntegrableOn w (Ioi 0))
    (hwmass : ∫ s in Ioi (0 : ℝ), w s = 1)
    (hwmean : IntegrableOn (fun s => s * w s) (Ioi 0))
    (hwvar : IntegrableOn (fun s => (s - intervalMean w) ^ 2 * w s) (Ioi 0))
    (Rinst : ℝ → ℝ) (τ : ℝ) :
    ((∃ A B : ℝ, ∀ s ≥ (0 : ℝ), Rinst (τ + s) = A + B * s) →
        caseReproductionOfInst Rinst w τ = Rinst (τ + intervalMean w)) ∧
      ∀ (R' R'' : ℝ → ℝ) (M : ℝ), (∀ x, HasDerivAt Rinst (R' x) x) →
        (∀ x, HasDerivAt R' (R'' x) x) → (∀ x, |R'' x| ≤ M) →
        IntegrableOn (fun s => Rinst (τ + s) * w s) (Ioi 0) →
        |caseReproductionOfInst Rinst w τ - Rinst (τ + intervalMean w)| ≤
          M / 2 * intervalVar w

end WantedExt.Biology.Epidemiology.WallingaTeunisCaseReproductionWanted
