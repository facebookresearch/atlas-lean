/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The coupled configuration prior of multinomial joint fine-mapping

Asimit, Rainbow, Fortune et al. fine-map two diseases jointly with a prior on configurations
`(M₁, M₂)` of causal-variant models that upweights configurations sharing a causal variant by a
factor `κ`, with a normalization `τ(|M₁|, |M₂|)` chosen so that the total prior mass of each
model-size class does not depend on `κ`.

For a region of `n` SNPs (`Fin n`) this module formalizes:

* `card_disjoint`, `card_disjoint_pairs`: of the `C(n, m) C(n, l)` pairs of models of sizes `m`
  and `l`, exactly `C(n, m) C(n − m, l)` are disjoint.
* `coupleWeight κ A B` (`1` for disjoint models, `κ` otherwise) and `sum_coupleWeight`: for a model
  `A` of size `m`, the weights of the size-`l` partners sum to
  `C(n − m, l) + κ (C(n, l) − C(n − m, l))`.
* `tau n m l κ = C(n, l)/(C(n − m, l) + κ (C(n, l) − C(n − m, l)))`, `tau_one` (`τ = 1` at `κ = 1`
  for `l ≤ n`; for `l > n` there are no size-`l` models and Lean's value `τ = 0` is only the
  totalized quotient), and `size_class_mass`: for every `κ > 0`, with priors that depend on a model
  only through its size, the coupled prior gives each size class `(m, l)` the same mass as the
  product prior. The source upweights sharing (`κ ≥ 1`, with `κ = 1` neutral); the algebra also
  covers downweighting, `0 < κ < 1`.
* `total_mass`: for `κ > 0`, the coupled prior's total mass is the product of the two marginal
  masses. This is a real-valued identity with no sign requirement on `π₁` and `π₂`; reading the
  coupled prior as a probability prior additionally needs nonnegative, normalized `π₁` and `π₂`, and
  then on actual model sizes `denom > 0`, `τ > 0` and every coupled entry is nonnegative, with total
  mass `1`.

* `multinomialProbability`, `multinomialLikelihood`: the exact shared-control multinomial-logistic
  model of Supplementary Note 3, Section 3.1, with one control baseline and one mutually exclusive
  disease class per individual, and outcomes that are conditionally independent across individuals
  given the predictors. The class probabilities are positive and sum to one, and the sample
  likelihood is positive.
* `pairScore`, `marginalScoreFirst`, `marginalPosteriorFirst`: the exact normalized two-disease
  configuration posterior built from size-only marginal priors and component evidence, with nonzero
  total evidence. It is a probability law for `κ > 0`, nonnegative priors and evidence and positive
  total evidence. `marginalScoreFirst_eq` gives the memory-efficient decomposition from
  Supplementary Note 3, Section 3.2: evidence from the second disease enters through its total and
  overlap-support sums.

The source's relation between the shared-control multinomial Bayes factor and the component
logistic Bayes factors is an unquantified large-sample approximation, supported there by Taylor
truncation and simulation. Its later display for the component offset also prints an extra `exp`
inconsistent with Eq. (11) and the immediately preceding `b' = b exp(η)`. This module does not
silently choose a repair, assert an error bound, or turn that approximation into a theorem. The
separate no-shared-controls Bayes-factor relation is also outside scope: formalizing it would
require a specified dataset, likelihood, and prior framework not introduced here. The numerical
calibration of `κ` from a target no-sharing probability is likewise not formalized.

## References

* [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint fine-mapping
  increases accuracy and identifies previously unreported associations in immune-mediated diseases*
  (Results, “Proposed method for fine-mapping multiple diseases”; Supplementary Note 3, §3.1,
  pp. 11–14; §3.2, Eqs. (13)–(14), pp. 17–18)][asimit2019mfm].
-/

open Finset

namespace Domains.Biology.StatisticalGenetics.MultinomialFineMapping

/-- The models of size `m` in a region of `n` SNPs.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., "Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in
immune-mediated diseases", Nature Communications 10 (2019), Supplementary Note 3, Section 3.2
(models of a given size). -/
abbrev sized (n m : ℕ) : Finset (Finset (Fin n)) := powersetCard m univ

/-- The size-`l` models disjoint from `A` are the size-`l` subsets of the complement of `A`.

Derived here. -/
theorem disjoint_filter_eq {n : ℕ} (A : Finset (Fin n)) (l : ℕ) :
    (sized n l).filter (fun B => Disjoint A B) = powersetCard l Aᶜ := by
  ext B
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
    subset_compl_iff_disjoint_left]
  exact and_comm

/-- For a model `A` of size `m`, exactly `C(n − m, l)` size-`l` models are disjoint from it.

Derived here.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2 (the count of disjoint pairs). -/
theorem card_disjoint {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m) (l : ℕ) :
    ((sized n l).filter (fun B => Disjoint A B)).card = (n - m).choose l := by
  rw [disjoint_filter_eq, card_powersetCard, card_compl, Fintype.card_fin, hA]

/-- **The disjoint pairs.** Of the pairs of models of sizes `m` and `l`, exactly
`C(n, m) C(n − m, l)` are disjoint.

Derived here.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2 (of the `C(n, m) C(n, l)` pairs, `C(n, m) C(n − m, l)` are
disjoint). -/
theorem card_disjoint_pairs (n m l : ℕ) :
    ∑ A ∈ sized n m, ((sized n l).filter (fun B => Disjoint A B)).card =
      n.choose m * (n - m).choose l := by
  rw [sum_congr rfl fun A hA => card_disjoint (mem_powersetCard.mp hA).2 l, sum_const,
    card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The coupling weight: `1` for disjoint models and `κ` for models sharing a variant.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2 (the prior display preceding Eq. (13), with the factor `κ` on
configurations sharing a causal variant). -/
def coupleWeight {n : ℕ} (κ : ℝ) (A B : Finset (Fin n)) : ℝ := if Disjoint A B then 1 else κ

/-- The denominator `C(n − m, l) + κ (C(n, l) − C(n − m, l))` of the normalization.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eq. (14). -/
def denom (n m l : ℕ) (κ : ℝ) : ℝ :=
  ((n - m).choose l : ℝ) + κ * ((n.choose l : ℝ) - ((n - m).choose l : ℝ))

/-- For a model `A` of size `m`, the coupling weights of the size-`l` partners sum to
`C(n − m, l) + κ (C(n, l) − C(n − m, l))`.

Derived here. -/
theorem sum_coupleWeight {n m : ℕ} {A : Finset (Fin n)} (hA : A.card = m) (l : ℕ) (κ : ℝ) :
    ∑ B ∈ sized n l, coupleWeight κ A B = denom n m l κ := by
  unfold coupleWeight denom
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, card_disjoint hA l]
  have h := card_filter_add_card_filter_not (s := sized n l) (fun B => Disjoint A B)
  rw [card_disjoint hA l, card_powersetCard, card_univ, Fintype.card_fin] at h
  have h' : (((sized n l).filter (fun B => ¬Disjoint A B)).card : ℝ) =
      (n.choose l : ℝ) - ((n - m).choose l : ℝ) := by
    have := congrArg (fun k : ℕ => (k : ℝ)) h
    push_cast at this
    linarith
  rw [h']
  ring

/-- The normalization `τ(m, l) = C(n, l)/(C(n − m, l) + κ (C(n, l) − C(n − m, l)))`.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eq. (14) (the model-size normalization `τ_{ij}`). -/
noncomputable def tau (n m l : ℕ) (κ : ℝ) : ℝ := (n.choose l : ℝ) / denom n m l κ

/-- Without coupling (`κ = 1`) the normalization is `1`, for `l ≤ n` (for `l > n` there are no
size-`l` models).

Derived here. -/
theorem tau_one {n l : ℕ} (hl : l ≤ n) (m : ℕ) : tau n m l 1 = 1 := by
  unfold tau denom
  have : (n.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl).ne'
  rw [one_mul, add_sub_cancel, div_self this]

/-- For `κ > 0`, `τ · (C(n − m, l) + κ (C(n, l) − C(n − m, l))) = C(n, l)`; when the denominator
vanishes so does `C(n, l)`, so the totalized quotient is still exact.

Derived here. -/
theorem tau_mul_denom (n m l : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    tau n m l κ * denom n m l κ = n.choose l := by
  unfold tau
  have hle : ((n - m).choose l : ℝ) ≤ (n.choose l : ℝ) := by
    exact_mod_cast Nat.choose_le_choose l (Nat.sub_le n m)
  have h0 : (0 : ℝ) ≤ ((n - m).choose l : ℝ) := Nat.cast_nonneg _
  rcases eq_or_ne (denom n m l κ) 0 with h | h
  · have hC : (n.choose l : ℝ) = 0 := by
      unfold denom at h
      nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hle)]
    rw [h, hC]; simp
  · field_simp

/-- **Each size class keeps its mass.** For `κ > 0` and priors `f`, `g` that depend on a model only
through its size, the coupled prior `f g τ(m, l) κ^{[M₁ ∩ M₂ ≠ ∅]}` gives the size class `(m, l)`
the same total mass as the product prior `f g`.

Derived here, from `sum_coupleWeight` and `tau_mul_denom`.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eqs. (13)–(14) (`τ` is chosen so that the total prior mass on
configurations with given model sizes does not depend on `κ`). -/
theorem size_class_mass (n m l : ℕ) {κ : ℝ} (hκ : 0 < κ) (f g : ℝ) :
    ∑ A ∈ sized n m, ∑ B ∈ sized n l, f * g * tau n m l κ * coupleWeight κ A B =
      ∑ _A ∈ sized n m, ∑ _B ∈ sized n l, f * g := by
  have inner : ∀ A ∈ sized n m,
      ∑ B ∈ sized n l, f * g * tau n m l κ * coupleWeight κ A B = f * g * n.choose l := by
    intro A hA
    rw [← mul_sum, sum_coupleWeight (mem_powersetCard.mp hA).2 l κ, mul_assoc,
      tau_mul_denom n m l hκ]
  rw [sum_congr rfl inner]
  simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The total mass.** For `κ > 0` and size-only priors `π₁(A) = f(|A|)`, `π₂(B) = g(|B|)`, the
coupled prior over all configurations has total mass `(∑ π₁)(∑ π₂)`. This real-valued identity
needs no sign condition; for nonnegative, normalized `π₁` and `π₂` the coupled prior is a
probability prior (its entries are then nonnegative and its total mass is `1`).

Derived here, by summing `size_class_mass` over the model sizes.

Source: J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., Nature Communications 10 (2019),
Supplementary Note 3, Section 3.2, Eqs. (13)–(14) (the coupled prior has total mass `1` whenever
the marginal priors do). -/
theorem total_mass (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (f g : ℕ → ℝ) :
    ∑ A ∈ (univ : Finset (Fin n)).powerset, ∑ B ∈ (univ : Finset (Fin n)).powerset,
        f A.card * g B.card * tau n A.card B.card κ * coupleWeight κ A B =
      (∑ A ∈ (univ : Finset (Fin n)).powerset, f A.card) *
        ∑ B ∈ (univ : Finset (Fin n)).powerset, g B.card := by
  have hdec : ∀ F : Finset (Fin n) → ℝ, ∑ A ∈ (univ : Finset (Fin n)).powerset, F A =
      ∑ m ∈ range (n + 1), ∑ A ∈ sized n m, F A := by
    intro F
    rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1))]
    · exact sum_congr rfl fun m _ => by rw [sized, powersetCard_eq_filter]
    · intro A _
      have := card_le_univ A
      rw [Fintype.card_fin] at this
      exact mem_range.mpr (by omega)
  rw [sum_mul_sum, hdec]
  rw [hdec (fun A => ∑ B ∈ (univ : Finset (Fin n)).powerset, f A.card * g B.card)]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_congr rfl fun A _ => hdec _, sum_congr rfl fun A _ => hdec _, sum_comm,
    sum_comm (s := sized n m)]
  refine sum_congr rfl fun l _ => ?_
  have e1 : ∑ A ∈ sized n m, ∑ B ∈ sized n l,
      f A.card * g B.card * tau n A.card B.card κ * coupleWeight κ A B =
      ∑ A ∈ sized n m, ∑ B ∈ sized n l, f m * g l * tau n m l κ * coupleWeight κ A B :=
    sum_congr rfl fun _ hA => sum_congr rfl fun _ hB => by
      rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
  have e2 : ∑ A ∈ sized n m, ∑ B ∈ sized n l, f A.card * g B.card =
      ∑ A ∈ sized n m, ∑ B ∈ sized n l, f m * g l :=
    sum_congr rfl fun _ hA => sum_congr rfl fun _ hB => by
      rw [(mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
  rw [e1, e2, size_class_mass n m l hκ]

/-! ### Exact shared-control multinomial likelihood -/

/-- A joint fine-mapping configuration assigns a finite causal-variant model to every disease. -/
abbrev Configuration (Disease Variant : Type*) := Disease → Finset Variant

/-- The linear predictor for disease `d` and individual `i`, restricted to the variants selected by
that disease's model in `C`.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.1, p. 11)][asimit2019mfm] (the baseline-category linear
predictor). -/
noncomputable def linearPredictor {Disease Variant Sample : Type*}
    (C : Configuration Disease Variant) (intercept : Disease → ℝ)
    (effect : Disease → Variant → ℝ) (genotype : Sample → Variant → ℝ)
    (i : Sample) (d : Disease) : ℝ :=
  intercept d + ∑ v ∈ C d, effect d v * genotype i v

/-- The multinomial-logistic normalizer with the pooled control group as the baseline class.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.1, p. 11)][asimit2019mfm] (the denominator of the multinomial
class probabilities). -/
noncomputable def multinomialNormalizer {Disease Variant Sample : Type*}
    [Fintype Disease] (C : Configuration Disease Variant)
    (intercept : Disease → ℝ) (effect : Disease → Variant → ℝ)
    (genotype : Sample → Variant → ℝ) (i : Sample) : ℝ :=
  1 + ∑ d, Real.exp (linearPredictor C intercept effect genotype i d)

/-- The shared-control multinomial probability of an individual's mutually exclusive class.
`none` is the pooled control group and `some d` is disease `d`.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.1, p. 11)][asimit2019mfm] (multinomial likelihood and
baseline-category logits). -/
noncomputable def multinomialProbability {Disease Variant Sample : Type*}
    [Fintype Disease] (C : Configuration Disease Variant)
    (intercept : Disease → ℝ) (effect : Disease → Variant → ℝ)
    (genotype : Sample → Variant → ℝ) (i : Sample) : Option Disease → ℝ
  | none => 1 / multinomialNormalizer C intercept effect genotype i
  | some d => Real.exp (linearPredictor C intercept effect genotype i d) /
      multinomialNormalizer C intercept effect genotype i

/-- The multinomial normalizer is strictly positive. -/
theorem multinomialNormalizer_pos {Disease Variant Sample : Type*}
    [Fintype Disease] (C : Configuration Disease Variant)
    (intercept : Disease → ℝ) (effect : Disease → Variant → ℝ)
    (genotype : Sample → Variant → ℝ) (i : Sample) :
    0 < multinomialNormalizer C intercept effect genotype i := by
  unfold multinomialNormalizer
  positivity

/-- Every multinomial class has strictly positive probability. -/
theorem multinomialProbability_pos {Disease Variant Sample : Type*}
    [Fintype Disease] (C : Configuration Disease Variant)
    (intercept : Disease → ℝ) (effect : Disease → Variant → ℝ)
    (genotype : Sample → Variant → ℝ) (i : Sample) (y : Option Disease) :
    0 < multinomialProbability C intercept effect genotype i y := by
  cases y with
  | none => exact one_div_pos.mpr (multinomialNormalizer_pos C intercept effect genotype i)
  | some d =>
      exact div_pos (Real.exp_pos _)
        (multinomialNormalizer_pos C intercept effect genotype i)

/-- The control probability plus all disease probabilities is one. -/
theorem sum_multinomialProbability {Disease Variant Sample : Type*}
    [Fintype Disease] (C : Configuration Disease Variant)
    (intercept : Disease → ℝ) (effect : Disease → Variant → ℝ)
    (genotype : Sample → Variant → ℝ) (i : Sample) :
    multinomialProbability C intercept effect genotype i none +
      ∑ d, multinomialProbability C intercept effect genotype i (some d) = 1 := by
  simp only [multinomialProbability, ← Finset.sum_div]
  rw [← add_div]
  exact div_self (multinomialNormalizer_pos C intercept effect genotype i).ne'

/-- The case probability in the disease-`d` versus control logistic model, using the same
linear predictor as the multinomial model.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.1, p. 11)][asimit2019mfm] (the component logistic probability
`θ`). -/
noncomputable def conditionalDiseaseProbability {Disease Variant Sample : Type*}
    (C : Configuration Disease Variant) (intercept : Disease → ℝ)
    (effect : Disease → Variant → ℝ) (genotype : Sample → Variant → ℝ)
    (i : Sample) (d : Disease) : ℝ :=
  Real.exp (linearPredictor C intercept effect genotype i d) /
    (1 + Real.exp (linearPredictor C intercept effect genotype i d))

/-- Conditioning the multinomial model on control or disease `d` gives the corresponding binary
logistic probability with the same coefficient vector.

Derived here from the source's definitions of the multinomial probability `φ` and component logistic
probability `θ`. The separate Begg–Gray statement about fitted estimates from two fits is not
formalized.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.1, p. 11)][asimit2019mfm] (definitions of `θ` and `φ`). -/
theorem conditional_multinomialProbability {Disease Variant Sample : Type*}
    [Fintype Disease] (C : Configuration Disease Variant)
    (intercept : Disease → ℝ) (effect : Disease → Variant → ℝ)
    (genotype : Sample → Variant → ℝ) (i : Sample) (d : Disease) :
    multinomialProbability C intercept effect genotype i (some d) /
        (multinomialProbability C intercept effect genotype i (some d) +
          multinomialProbability C intercept effect genotype i none) =
      conditionalDiseaseProbability C intercept effect genotype i d := by
  unfold multinomialProbability conditionalDiseaseProbability
  have hZ := (multinomialNormalizer_pos C intercept effect genotype i).ne'
  have hE : 1 + Real.exp (linearPredictor C intercept effect genotype i d) ≠ 0 := by
    positivity
  field_simp
  ring

/-- The exact likelihood of mutually exclusive disease/control outcomes under the shared-control
multinomial model, when the outcomes are conditionally independent across individuals given the
predictors.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.1, p. 11)][asimit2019mfm]. -/
noncomputable def multinomialLikelihood {Disease Variant Sample : Type*}
    [Fintype Disease] [Fintype Sample]
    (C : Configuration Disease Variant) (intercept : Disease → ℝ)
    (effect : Disease → Variant → ℝ) (genotype : Sample → Variant → ℝ)
    (outcome : Sample → Option Disease) : ℝ :=
  ∏ i, multinomialProbability C intercept effect genotype i (outcome i)

/-- The exact multinomial likelihood is strictly positive. -/
theorem multinomialLikelihood_pos {Disease Variant Sample : Type*}
    [Fintype Disease] [Fintype Sample]
    (C : Configuration Disease Variant) (intercept : Disease → ℝ)
    (effect : Disease → Variant → ℝ) (genotype : Sample → Variant → ℝ)
    (outcome : Sample → Option Disease) :
    0 < multinomialLikelihood C intercept effect genotype outcome := by
  exact Finset.prod_pos fun i _ =>
    multinomialProbability_pos C intercept effect genotype i (outcome i)

/-! ### Exact two-disease configuration and marginal posteriors -/

/-- All causal-variant models in a region of `n` variants. -/
abbrev allModels (n : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset

/-- The normalization `τ` is positive for an actual model size and positive `κ`. -/
theorem tau_pos_of_le {n m l : ℕ} {κ : ℝ} (hl : l ≤ n) (hκ : 0 < κ) :
    0 < tau n m l κ := by
  let a : ℝ := (n - m).choose l
  let b : ℝ := n.choose l
  have hab : a ≤ b := by
    dsimp [a, b]
    exact_mod_cast Nat.choose_le_choose l (Nat.sub_le n m)
  have ha : 0 ≤ a := by positivity
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast Nat.choose_pos hl
  have hden : 0 < a + κ * (b - a) := by
    rcases hab.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero, add_zero]
      exact hb
    · exact add_pos_of_nonneg_of_pos ha (mul_pos hκ (sub_pos.mpr h))
  change 0 < b / (a + κ * (b - a))
  exact div_pos hb hden

/-- The coupling weight is positive when `κ` is positive. -/
theorem coupleWeight_pos {n : ℕ} {κ : ℝ} (hκ : 0 < κ) (A B : Finset (Fin n)) :
    0 < coupleWeight κ A B := by
  unfold coupleWeight
  split <;> positivity

/-- The coupled prior weight of a pair of disease models. The functions `f` and `g` are the
marginal prior weights by model size.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.2, Eqs. (13)–(14), pp. 17–18)][asimit2019mfm]. -/
noncomputable def pairPriorWeight (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (A B : Finset (Fin n)) : ℝ :=
  f A.card * g B.card * tau n A.card B.card κ * coupleWeight κ A B

/-- For `κ > 0`, summing `pairPriorWeight` over all model pairs recovers the product of the two
marginal prior masses. -/
theorem sum_pairPriorWeight (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (f g : ℕ → ℝ) :
    ∑ A ∈ allModels n, ∑ B ∈ allModels n, pairPriorWeight n κ f g A B =
      (∑ A ∈ allModels n, f A.card) * ∑ B ∈ allModels n, g B.card := by
  simpa only [allModels, pairPriorWeight] using total_mass n hκ f g

/-- Coupled prior weights are nonnegative on the prior domain. -/
theorem pairPriorWeight_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {f g : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (hg : ∀ l, 0 ≤ g l)
    (A B : Finset (Fin n)) : 0 ≤ pairPriorWeight n κ f g A B := by
  have hB : B.card ≤ n := by
    simpa using Finset.card_le_univ B
  unfold pairPriorWeight
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (hf _) (hg _)) (tau_pos_of_le hB hκ).le)
    (coupleWeight_pos hκ A B).le

/-- Evidence from all models of the second disease before the overlap upweighting. The supplied
component evidence may already include any chosen model-size offset.

Derived here as an algebraic helper for the source's memory-efficient marginal decomposition. -/
noncomputable def partnerBaseEvidence (n : ℕ) (κ : ℝ) (g : ℕ → ℝ)
    (evidence : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ B ∈ allModels n, g B.card * evidence B * tau n A.card B.card κ

/-- The part of `partnerBaseEvidence` carried by second-disease models that overlap `A`.

Derived here as an algebraic helper for the source's memory-efficient marginal decomposition. -/
noncomputable def partnerOverlapEvidence (n : ℕ) (κ : ℝ) (g : ℕ → ℝ)
    (evidence : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ B ∈ allModels n,
    if Disjoint A B then 0 else g B.card * evidence B * tau n A.card B.card κ

/-- Evidence from the second disease after applying the overlap upweighting.

Derived here as the finite weighted sum used by the source's marginal decomposition. -/
noncomputable def partnerWeightedEvidence (n : ℕ) (κ : ℝ) (g : ℕ → ℝ)
    (evidence : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ B ∈ allModels n,
    g B.card * evidence B * tau n A.card B.card κ * coupleWeight κ A B

/-- The overlap-weighted partner evidence is its baseline value plus `κ - 1` times the part
supported on overlapping models.

Derived here by splitting the source's overlap weight into its baseline and overlap correction.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.2, p. 18)][asimit2019mfm] (the bracketed memory-efficient
marginal decomposition). -/
theorem partnerWeightedEvidence_eq (n : ℕ) (κ : ℝ) (g : ℕ → ℝ)
    (evidence : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    partnerWeightedEvidence n κ g evidence A =
      partnerBaseEvidence n κ g evidence A +
        (κ - 1) * partnerOverlapEvidence n κ g evidence A := by
  unfold partnerWeightedEvidence partnerBaseEvidence partnerOverlapEvidence
  calc
    (∑ B ∈ allModels n,
        g B.card * evidence B * tau n A.card B.card κ * coupleWeight κ A B) =
      ∑ B ∈ allModels n, (g B.card * evidence B * tau n A.card B.card κ +
        (κ - 1) * if Disjoint A B then 0 else
          g B.card * evidence B * tau n A.card B.card κ) := by
        refine Finset.sum_congr rfl fun B _ => ?_
        by_cases h : Disjoint A B
        · simp [coupleWeight, h]
        · simp [coupleWeight, h]
          ring
    _ = (∑ B ∈ allModels n, g B.card * evidence B * tau n A.card B.card κ) +
        ∑ B ∈ allModels n, ((κ - 1) * if Disjoint A B then 0 else
          g B.card * evidence B * tau n A.card B.card κ) := by
        rw [Finset.sum_add_distrib]
    _ = (∑ B ∈ allModels n, g B.card * evidence B * tau n A.card B.card κ) +
        (κ - 1) * ∑ B ∈ allModels n, (if Disjoint A B then 0 else
          g B.card * evidence B * tau n A.card B.card κ) := by
        congr 1
        rw [Finset.mul_sum]

/-- The unnormalized posterior score of a two-disease configuration, using component evidence
`evidence₁`, `evidence₂` and the coupled prior. The evidence inputs can be exact Bayes factors or a
source-chosen approximation; this definition itself asserts no approximation theorem.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.2, pp. 17–18)][asimit2019mfm] (the posterior numerator: coupled
prior weight times the two component Bayes factors). -/
noncomputable def pairScore (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) : ℝ :=
  pairPriorWeight n κ f g A B * evidence₁ A * evidence₂ B

/-- Configuration scores are nonnegative for `κ > 0` and nonnegative priors and component evidence.
-/
theorem pairScore_nonneg {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {f g : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (hg : ∀ l, 0 ≤ g l)
    {evidence₁ evidence₂ : Finset (Fin n) → ℝ}
    (hevidence₁ : ∀ A, 0 ≤ evidence₁ A) (hevidence₂ : ∀ B, 0 ≤ evidence₂ B)
    (A B : Finset (Fin n)) : 0 ≤ pairScore n κ f g evidence₁ evidence₂ A B := by
  unfold pairScore
  exact mul_nonneg (mul_nonneg (pairPriorWeight_nonneg hκ hf hg A B) (hevidence₁ A))
    (hevidence₂ B)

/-- The unnormalized marginal score of first-disease model `A`.

Derived here by summing the two-disease configuration scores over partner models. -/
noncomputable def marginalScoreFirst (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ B ∈ allModels n, pairScore n κ f g evidence₁ evidence₂ A B

/-- **Memory-efficient marginal score.** The first disease's model score is its own prior times
component evidence, multiplied by the second disease's total evidence plus `κ - 1` times the
second-disease evidence on models sharing a variant with it. Both sums weight a second-disease
model `B` by `g(card B)` times `τ(card A, card B)`.

Derived here as exact finite-sum algebra conditional on the supplied component evidence; it does not
promote Section 3.1's unquantified Bayes-factor approximation to a theorem.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.2, p. 18)][asimit2019mfm] (the bracketed memory-efficient
marginal decomposition). -/
theorem marginalScoreFirst_eq (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    marginalScoreFirst n κ f g evidence₁ evidence₂ A =
      f A.card * evidence₁ A * (partnerBaseEvidence n κ g evidence₂ A +
        (κ - 1) * partnerOverlapEvidence n κ g evidence₂ A) := by
  rw [← partnerWeightedEvidence_eq]
  unfold marginalScoreFirst pairScore pairPriorWeight partnerWeightedEvidence
  calc
    (∑ B ∈ allModels n,
        f A.card * g B.card * tau n A.card B.card κ * coupleWeight κ A B *
          evidence₁ A * evidence₂ B) =
      ∑ B ∈ allModels n, f A.card * evidence₁ A *
        (g B.card * evidence₂ B * tau n A.card B.card κ * coupleWeight κ A B) := by
          refine Finset.sum_congr rfl fun B _ => ?_
          ring
    _ = f A.card * evidence₁ A *
        ∑ B ∈ allModels n,
          g B.card * evidence₂ B * tau n A.card B.card κ * coupleWeight κ A B := by
          rw [Finset.mul_sum]

/-- The normalizing evidence summed over all two-disease configurations.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.2, pp. 17–18)][asimit2019mfm] (the denominator obtained by
summing the configuration posterior numerators). -/
noncomputable def pairNormalizer (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ) : ℝ :=
  ∑ A ∈ allModels n, marginalScoreFirst n κ f g evidence₁ evidence₂ A

/-- The configuration evidence is strictly positive when `κ > 0` and priors and component evidence
are nonnegative and give the pair of null models positive weight. -/
theorem pairNormalizer_pos {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {f g : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (hg : ∀ l, 0 ≤ g l)
    {evidence₁ evidence₂ : Finset (Fin n) → ℝ}
    (hevidence₁ : ∀ A, 0 ≤ evidence₁ A) (hevidence₂ : ∀ B, 0 ≤ evidence₂ B)
    (hf0 : 0 < f 0) (hg0 : 0 < g 0)
    (hevidence₁0 : 0 < evidence₁ ∅) (hevidence₂0 : 0 < evidence₂ ∅) :
    0 < pairNormalizer n κ f g evidence₁ evidence₂ := by
  have hempty : 0 < pairScore n κ f g evidence₁ evidence₂ ∅ ∅ := by
    simp only [pairScore, pairPriorWeight, card_empty]
    have htau : tau n 0 0 κ = 1 := by
      simp [tau, denom]
    rw [htau]
    have hcouple : coupleWeight κ (∅ : Finset (Fin n)) ∅ = 1 := by
      unfold coupleWeight
      simp only [Finset.disjoint_empty_left, ite_true]
    rw [hcouple]
    simp only [mul_one]
    positivity
  unfold pairNormalizer marginalScoreFirst
  refine Finset.sum_pos'
    (fun A _ => Finset.sum_nonneg fun B _ =>
      pairScore_nonneg hκ hf hg hevidence₁ hevidence₂ A B) ?_
  refine ⟨∅, by simp [allModels], ?_⟩
  refine Finset.sum_pos'
    (fun B _ => pairScore_nonneg hκ hf hg hevidence₁ hevidence₂ ∅ B) ?_
  exact ⟨∅, by simp [allModels], hempty⟩

/-- The normalized posterior probability of a two-disease configuration, with Lean's totalized
value `0` when the evidence denominator vanishes. The probability reading is for `κ > 0`,
nonnegative priors and evidence, and strictly positive total configuration evidence; for other
inputs this is only a normalized score.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.2, pp. 17–18)][asimit2019mfm] (the normalized two-disease
configuration posterior). -/
noncomputable def pairPosterior (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ) (A B : Finset (Fin n)) : ℝ :=
  pairScore n κ f g evidence₁ evidence₂ A B /
    pairNormalizer n κ f g evidence₁ evidence₂

/-- The normalized marginal posterior of first-disease model `A`.

Source: [J. L. Asimit, D. B. Rainbow, M. D. Fortune et al., *Stochastic search and joint
fine-mapping increases accuracy and identifies previously unreported associations in immune-mediated
diseases* (Supplementary Note 3, §3.2, p. 18)][asimit2019mfm] (the first-disease marginal
obtained by summing over second-disease models). -/
noncomputable def marginalPosteriorFirst (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) : ℝ :=
  ∑ B ∈ allModels n, pairPosterior n κ f g evidence₁ evidence₂ A B

/-- A marginal posterior is its unnormalized score divided by the common configuration evidence. -/
theorem marginalPosteriorFirst_eq (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    marginalPosteriorFirst n κ f g evidence₁ evidence₂ A =
      marginalScoreFirst n κ f g evidence₁ evidence₂ A /
        pairNormalizer n κ f g evidence₁ evidence₂ := by
  simp only [marginalPosteriorFirst, pairPosterior, marginalScoreFirst, ← Finset.sum_div]

/-- The first-disease marginal posterior sums to one whenever the configuration evidence is
nonzero. -/
theorem sum_marginalPosteriorFirst (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ)
    (h : pairNormalizer n κ f g evidence₁ evidence₂ ≠ 0) :
    ∑ A ∈ allModels n, marginalPosteriorFirst n κ f g evidence₁ evidence₂ A = 1 := by
  simp only [marginalPosteriorFirst_eq, ← Finset.sum_div]
  exact div_self h

/-- The joint posterior over all pairs of disease models sums to one whenever the configuration
evidence is nonzero. -/
theorem sum_pairPosterior (n : ℕ) (κ : ℝ) (f g : ℕ → ℝ)
    (evidence₁ evidence₂ : Finset (Fin n) → ℝ)
    (h : pairNormalizer n κ f g evidence₁ evidence₂ ≠ 0) :
    ∑ A ∈ allModels n, ∑ B ∈ allModels n,
      pairPosterior n κ f g evidence₁ evidence₂ A B = 1 := by
  unfold pairPosterior pairNormalizer marginalScoreFirst
  simp only [← Finset.sum_div]
  exact div_self h

/-- For `κ > 0` and nonnegative priors and evidence with positive null-model mass, the pair
posterior is nonnegative and its joint mass is one. -/
theorem pairPosterior_isProbability {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    {f g : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (hg : ∀ l, 0 ≤ g l)
    {evidence₁ evidence₂ : Finset (Fin n) → ℝ}
    (hevidence₁ : ∀ A, 0 ≤ evidence₁ A) (hevidence₂ : ∀ B, 0 ≤ evidence₂ B)
    (hf0 : 0 < f 0) (hg0 : 0 < g 0)
    (hevidence₁0 : 0 < evidence₁ ∅) (hevidence₂0 : 0 < evidence₂ ∅) :
    (∀ A B, 0 ≤ pairPosterior n κ f g evidence₁ evidence₂ A B) ∧
      ∑ A ∈ allModels n, ∑ B ∈ allModels n,
        pairPosterior n κ f g evidence₁ evidence₂ A B = 1 := by
  have hZ := pairNormalizer_pos hκ hf hg hevidence₁ hevidence₂ hf0 hg0
    hevidence₁0 hevidence₂0
  refine ⟨fun A B => ?_, sum_pairPosterior n κ f g evidence₁ evidence₂ hZ.ne'⟩
  exact div_nonneg (pairScore_nonneg hκ hf hg hevidence₁ hevidence₂ A B) hZ.le

end Domains.Biology.StatisticalGenetics.MultinomialFineMapping
