/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.AscPochhammer
public import MathlibExt.Probability.Distributions.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# The Dirichlet–multinomial marginal likelihood

Let `ι` be a finite set of categories, `α : ι → ℝ` positive Dirichlet parameters and `c : ι → ℕ`
the category counts of an ordered sample of `n = ∑ᵢ cᵢ` observations. Drawing a probability
vector `θ` from `Dir(α)` and then the observations independently from `θ` gives the sample the
probability `∫ ∏ᵢ θᵢ ^ cᵢ dDir(α)(θ)`, which is the Dirichlet–multinomial marginal likelihood
`dirichletMarginal α c = Γ(∑ᵢ αᵢ) / Γ(∑ᵢ αᵢ + n) · ∏ᵢ Γ(αᵢ + cᵢ) / Γ(αᵢ)`
(`lintegral_prod_pow_dirichletMeasure`). It has no multinomial coefficient because the sample
is ordered.

## Main results

* `dirichletMarginal_eq_prod_ascPochhammer`: the marginal likelihood is `∏ᵢ αᵢ⁽ᶜⁱ⁾ / (∑ᵢ αᵢ)⁽ⁿ⁾`,
  with rising factorials `a⁽ᵐ⁾ = a (a + 1) ⋯ (a + m - 1)`.
* `lintegral_prod_pow_dirichletMeasure`, `lintegral_prod_pow_dirichletMeasure_equiv`: it is the
  integral of the likelihood `∏ᵢ θᵢ ^ cᵢ` against MathlibExt's `dirichletMeasure α`, for the
  categories `Fin (n + 1)` and for any finite set of categories with an enumeration.
* `dirichletMarginal_add_indicator`: one more observation of category `j` multiplies it by the
  predictive probability `(αⱼ + cⱼ) / (∑ᵢ αᵢ + n)`.
* `sum_dirichletMarginal_prod`: for categories `ι × κ`, summing over the second coordinates of an
  ordered sample gives the marginal likelihood of its first coordinates with the parameters
  `∑ⱼ α (i, j)`.
* `abs_log_ascPochhammer_sub_le`: `log a⁽ᵐ⁾ = m log m - m + O(1 + log m)`, with an explicit
  constant.
* `exists_abs_log_dirichletMarginal_sub_le`: the log marginal likelihood differs from the
  maximized log-likelihood `∑ᵢ cᵢ log (cᵢ / n)` by at most `K (1 + log n)`, with `K` depending
  only on `α`.

## References

* L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of residues in
  protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
  <https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
  equations (2)–(5).
-/

@[expose] public section

set_option autoImplicit false

open Finset Real MeasureTheory
open scoped ENNReal Nat

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- **Dirichlet–multinomial marginal likelihood.** For Dirichlet parameters `α : ι → ℝ` and
category counts `c : ι → ℕ` with total `n = ∑ᵢ cᵢ`, the real number
`Γ(∑ᵢ αᵢ) / Γ(∑ᵢ αᵢ + n) · ∏ᵢ Γ(αᵢ + cᵢ) / Γ(αᵢ)`.
For positive parameters it is the integral of the likelihood `∏ᵢ θᵢ ^ cᵢ` of an ordered sample
with counts `c` against `Dir(α)` (`lintegral_prod_pow_dirichletMeasure`).

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2), the case of 20 categories and `αᵢ = λ`. -/
noncomputable def dirichletMarginal (α : ι → ℝ) (c : ι → ℕ) : ℝ :=
  Gamma (∑ i, α i) / Gamma (∑ i, α i + ∑ i, (c i : ℝ)) * ∏ i, Gamma (α i + c i) / Gamma (α i)

private theorem sum_pos_of_forall_pos [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    0 < ∑ i, α i :=
  Finset.sum_pos (fun i _ => hα i) Finset.univ_nonempty

/-- **Rising-factorial form of the marginal likelihood.** If `ι` is nonempty and `αᵢ > 0` for
every category `i`, then `dirichletMarginal α c = ∏ᵢ αᵢ⁽ᶜⁱ⁾ / (∑ᵢ αᵢ)⁽ⁿ⁾`, where
`n = ∑ᵢ cᵢ` and `a⁽ᵐ⁾ = a (a + 1) ⋯ (a + m - 1)` is the rising factorial (`ascPochhammer`).

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2), rewritten with `Γ(a + m) = a⁽ᵐ⁾ Γ(a)`. -/
theorem dirichletMarginal_eq_prod_ascPochhammer [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (c : ι → ℕ) :
    dirichletMarginal α c =
      (∏ i, (ascPochhammer ℝ (c i)).eval (α i)) /
        (ascPochhammer ℝ (∑ i, c i)).eval (∑ i, α i) := by
  have hS := sum_pos_of_forall_pos hα
  have h1 : ∀ i, Gamma (α i + c i) / Gamma (α i) = (ascPochhammer ℝ (c i)).eval (α i) := by
    intro i
    rw [Real.Gamma_add_nat_eq (c i) (fun j _ => by have := hα i; positivity), mul_div_assoc,
      div_self (Real.Gamma_pos_of_pos (hα i)).ne', mul_one]
  have h2 : Gamma (∑ i, α i + ∑ i, (c i : ℝ)) =
      (ascPochhammer ℝ (∑ i, c i)).eval (∑ i, α i) * Gamma (∑ i, α i) := by
    rw [← Nat.cast_sum, Real.Gamma_add_nat_eq _ (fun j _ => by positivity)]
  rw [dirichletMarginal, Finset.prod_congr rfl (fun i _ => h1 i), h2]
  have := (Real.Gamma_pos_of_pos hS).ne'
  have := (ascPochhammer_pos (∑ i, c i) _ hS).ne'
  field_simp

/-- **Positivity of the marginal likelihood.** If `ι` is nonempty and `αᵢ > 0` for every
category `i`, then `dirichletMarginal α c > 0` for all counts `c`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2). -/
theorem dirichletMarginal_pos [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (c : ι → ℕ) :
    0 < dirichletMarginal α c := by
  rw [dirichletMarginal_eq_prod_ascPochhammer hα]
  exact div_pos (Finset.prod_pos fun i _ => ascPochhammer_pos _ _ (hα i))
    (ascPochhammer_pos _ _ (sum_pos_of_forall_pos hα))

/-- **The empty sample has marginal likelihood one.** If `ι` is nonempty and `αᵢ > 0` for every
category `i`, then `dirichletMarginal α 0 = 1`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2) with `n = 0`. -/
theorem dirichletMarginal_zero [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    dirichletMarginal α (fun _ => 0) = 1 := by
  simp [dirichletMarginal_eq_prod_ascPochhammer hα]

/-- **Sequential Pólya update of the marginal likelihood.** If `ι` is nonempty and `αᵢ > 0` for
every category `i`, then adding one observation of category `j` to counts `c` with total `n`
multiplies the marginal likelihood by the predictive probability `(αⱼ + cⱼ) / (∑ᵢ αᵢ + n)`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2). -/
theorem dirichletMarginal_add_indicator [Nonempty ι] [DecidableEq ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (c : ι → ℕ) (j : ι) :
    dirichletMarginal α (fun i => c i + if i = j then 1 else 0) =
      dirichletMarginal α c * ((α j + c j) / (∑ i, α i + ∑ i, (c i : ℝ))) := by
  have hS := sum_pos_of_forall_pos hα
  rw [dirichletMarginal_eq_prod_ascPochhammer hα, dirichletMarginal_eq_prod_ascPochhammer hα]
  have hsum : ∑ i, (c i + if i = j then 1 else 0) = (∑ i, c i) + 1 := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j (fun _ => 1)]
    simp
  have hne : ∀ i ∈ univ.erase j, (ascPochhammer ℝ (c i + if i = j then 1 else 0)).eval (α i) =
      (ascPochhammer ℝ (c i)).eval (α i) := fun i hi => by simp [Finset.ne_of_mem_erase hi]
  have hprod : ∏ i, (ascPochhammer ℝ (c i + if i = j then 1 else 0)).eval (α i) =
      (∏ i, (ascPochhammer ℝ (c i)).eval (α i)) * (α j + c j) := by
    rw [← Finset.mul_prod_erase _ _ (mem_univ j),
      ← Finset.mul_prod_erase univ (fun i => (ascPochhammer ℝ (c i)).eval (α i)) (mem_univ j),
      Finset.prod_congr rfl hne]
    simp only [↓reduceIte, ascPochhammer_succ_eval]
    ring
  rw [hsum, hprod, ascPochhammer_succ_eval]
  have := (ascPochhammer_pos (∑ i, c i) _ hS).ne'
  have h3 : (0 : ℝ) < ∑ i, α i + ((∑ i, c i : ℕ) : ℝ) := by positivity
  push_cast at h3 ⊢
  field_simp

/-- **Relabeling the categories.** For an equivalence `e : κ ≃ ι`, parameters `α` and counts
`c` on `ι`, `dirichletMarginal (α ∘ e) (c ∘ e) = dirichletMarginal α c`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2). -/
theorem dirichletMarginal_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (α : ι → ℝ)
    (c : ι → ℕ) : dirichletMarginal (α ∘ e) (c ∘ e) = dirichletMarginal α c := by
  simp only [dirichletMarginal, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i => α i), Equiv.sum_comp e (fun i => (c i : ℝ)),
    Equiv.prod_comp e (fun i => Gamma (α i + c i) / Gamma (α i))]

/-- **The marginal likelihood is a Dirichlet integral.** If `αᵢ > 0` for every
`i : Fin (n + 1)`, then for all counts `c`, integrating the likelihood `∏ᵢ θᵢ ^ cᵢ` of an ordered
sample with counts `c` against the Dirichlet distribution `Dir(α)` gives
`dirichletMarginal α c`. The integral is a lower Lebesgue integral of
`∏ᵢ ENNReal.ofReal (θᵢ) ^ cᵢ`; `Dir(α)` is concentrated on probability vectors
(`ae_dirichletMeasure`).

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equation (2), "integrating over all possible distributions". -/
theorem lintegral_prod_pow_dirichletMeasure {n : ℕ} {α : Fin (n + 1) → ℝ} (hα : ∀ i, 0 < α i)
    (c : Fin (n + 1) → ℕ) :
    ∫⁻ θ, ∏ i, ENNReal.ofReal (θ i) ^ c i ∂dirichletMeasure α =
      ENNReal.ofReal (dirichletMarginal α c) := by
  have hk : ∀ i, 0 < α i + c i := fun i => by have := hα i; positivity
  have := isProbabilityMeasure_dirichletMeasure hk
  have h := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) => μ Set.univ)
    (withDensity_prod_pow_dirichletMeasure hα c)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, smul_apply,
    measure_univ, smul_eq_mul, mul_one] at h
  rw [h]
  congr 1
  have hS := sum_pos_of_forall_pos hα
  have := (Real.Gamma_pos_of_pos hS).ne'
  have := (Real.Gamma_pos_of_pos (sum_pos_of_forall_pos hk)).ne'
  have : ∏ i, Gamma (α i) ≠ 0 := (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (hα i)).ne'
  simp only [multiBeta, dirichletMarginal, Finset.sum_add_distrib, Finset.prod_div_distrib]
  field_simp

/-- **Dirichlet integral over enumerated categories.** For an enumeration
`e : ι ≃ Fin (n + 1)` and `αᵢ > 0` for every `i : ι`, integrating
`∏ᵢ ENNReal.ofReal (θ (e i)) ^ cᵢ` against the Dirichlet distribution with the parameters
`α ∘ e.symm` gives `dirichletMarginal α c`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
equations (2) and (3). -/
theorem lintegral_prod_pow_dirichletMeasure_equiv {n : ℕ} (e : ι ≃ Fin (n + 1)) {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) (c : ι → ℕ) :
    ∫⁻ θ, ∏ i, ENNReal.ofReal (θ (e i)) ^ c i ∂dirichletMeasure (α ∘ e.symm) =
      ENNReal.ofReal (dirichletMarginal α c) := by
  have h := lintegral_prod_pow_dirichletMeasure (α := α ∘ e.symm) (fun i => hα _) (c ∘ e.symm)
  have hprod : ∀ θ : Fin (n + 1) → ℝ, ∏ i, ENNReal.ofReal (θ (e i)) ^ c i =
      ∏ i, ENNReal.ofReal (θ i) ^ (c ∘ e.symm) i :=
    fun θ => Fintype.prod_equiv e _ _ (fun i => by simp)
  simp_rw [hprod]
  rw [h, dirichletMarginal_comp_equiv]

-- Counting the positions of a value in a sequence of length `N + 1`.
private theorem card_filter_fin_succ {β : Type*} [DecidableEq β] {N : ℕ} (f : Fin (N + 1) → β)
    (b : β) : #{k | f k = b} = #{k : Fin N | f k.succ = b} + if b = f 0 then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
  simp only [eq_comm (a := b)]

private theorem sum_card_filter {β : Type*} [Fintype β] [DecidableEq β] {N : ℕ}
    (f : Fin N → β) : ∑ b, #{k | f k = b} = N := by
  rw [← Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (f k)), Finset.card_univ,
    Fintype.card_fin]

omit [Fintype ι] in
private theorem sum_card_filter_prod_mk {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {N : ℕ} (s : Fin N → ι) (t : Fin N → κ) (a : ι) :
    ∑ j, #{k | (s k, t k) = (a, j)} = #{k | s k = a} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := t) (t := Finset.univ)
    (fun k _ => Finset.mem_univ (t k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.filter_filter]
  simp only [Prod.mk.injEq]

/-- **Merging the second coordinate of the categories.** Let `ι` and `κ` be nonempty finite sets
and `α (i, j) > 0` for every category `(i, j)` of `ι × κ`. For every sequence `s` of `N` first
coordinates, summing the marginal likelihood of the ordered pair sample `(s k, t k)` over all
sequences `t` of second coordinates gives the marginal likelihood of `s` with the parameters
`∑ⱼ α (i, j)`. So on samples of first coordinates the pair model and the model with the summed
parameters have the same marginal likelihoods.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the consistency condition `λ = 20 λ'` stated after equation (3). -/
theorem sum_dirichletMarginal_prod {κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] {α : ι × κ → ℝ} (hα : ∀ p, 0 < α p) {N : ℕ} (s : Fin N → ι) :
    ∑ t : Fin N → κ, dirichletMarginal α (fun p => #{k | (s k, t k) = p}) =
      dirichletMarginal (fun i => ∑ j, α (i, j)) (fun i => #{k | s k = i}) := by
  have hβ : ∀ i, 0 < ∑ j, α (i, j) := fun i => sum_pos_of_forall_pos fun j => hα (i, j)
  induction N with
  | zero =>
    simp [dirichletMarginal_zero hα, dirichletMarginal_zero hβ]
  | succ N ih =>
    have hsplit : ∑ t : Fin (N + 1) → κ, dirichletMarginal α (fun p => #{k | (s k, t k) = p}) =
        ∑ q : κ × (Fin N → κ), dirichletMarginal α
          (fun p => #{k | (s k, (Fin.cons q.1 q.2 : Fin (N + 1) → κ) k) = p}) :=
      (Fintype.sum_equiv (Fin.consEquiv fun _ => κ) _ _ (fun q => rfl)).symm
    rw [hsplit, Fintype.sum_prod_type]
    have hcnt : ∀ (j : κ) (t : Fin N → κ),
        (fun p => #{k | (s k, (Fin.cons j t : Fin (N + 1) → κ) k) = p}) =
          fun p => #{k : Fin N | (s k.succ, t k) = p} + if p = (s 0, j) then 1 else 0 := by
      intro j t
      funext p
      rw [card_filter_fin_succ (fun k => (s k, (Fin.cons j t : Fin (N + 1) → κ) k))]
      simp
    have hcnt' : (fun i => #{k | s k = i}) =
        fun i => #{k : Fin N | s k.succ = i} + if i = s 0 then 1 else 0 := by
      funext i
      rw [card_filter_fin_succ s]
    simp_rw [hcnt, dirichletMarginal_add_indicator hα]
    rw [hcnt', dirichletMarginal_add_indicator hβ, ← ih (fun k => s k.succ)]
    have hN : ∀ t : Fin N → κ, ∑ p, (#{k : Fin N | (s k.succ, t k) = p} : ℝ) = N := by
      intro t
      exact_mod_cast sum_card_filter (fun k => (s k.succ, t k))
    have hNs : ∑ i, (#{k : Fin N | s k.succ = i} : ℝ) = N := by
      exact_mod_cast sum_card_filter (fun k => s k.succ)
    have hαβ : ∑ p, α p = ∑ i, ∑ j, α (i, j) := Fintype.sum_prod_type α
    simp_rw [hN, hNs, ← hαβ]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [← Nat.cast_sum, sum_card_filter_prod_mk (fun k => s k.succ) t (s 0)]

private theorem abs_log_ratio_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    |log ((a + m) / (m + 1))| ≤ |a - 1| * (1 + 1 / a) / (m + 1) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  have ham : 0 < a + m := by positivity
  have hx : 0 < (a + m) / (m + 1) := div_pos ham hm
  have hb : (m + 1 : ℝ) ≤ (1 + 1 / a) * (a + m) := by
    rw [show (1 + 1 / a) * (a + m) = a + m + 1 + m / a by field_simp; ring]
    have : 0 ≤ (m : ℝ) / a := by positivity
    linarith
  rw [abs_le]
  constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos hx
    have h2 : 1 - ((a + m) / (m + 1))⁻¹ = (a - 1) / (a + m) := by field_simp; ring
    have h3 : |a - 1| / (a + m) ≤ |a - 1| * (1 + 1 / a) / (m + 1) := by
      rw [div_le_div_iff₀ ham hm]
      nlinarith [abs_nonneg (a - 1)]
    have h4 : -(|a - 1| / (a + m)) ≤ (a - 1) / (a + m) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_abs_le _) ham.le
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hx
    have h2 : (a + m) / (m + 1) - 1 = (a - 1) / (m + 1) := by field_simp; ring
    have h3 : (a - 1) / (m + 1) ≤ |a - 1| * (1 + 1 / a) / (m + 1) := by
      apply div_le_div_of_nonneg_right _ hm.le
      have : 0 ≤ |a - 1| * (1 / a) := by positivity
      nlinarith [le_abs_self (a - 1)]
    linarith

private theorem abs_log_ascPochhammer_sub_log_factorial_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    |log ((ascPochhammer ℝ m).eval a) - log (m ! : ℝ)| ≤ |a - 1| * (1 + 1 / a) * (1 + log m) := by
  suffices h : |log ((ascPochhammer ℝ m).eval a) - log (m ! : ℝ)| ≤
      |a - 1| * (1 + 1 / a) * (harmonic m : ℝ) from
    h.trans (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (by positivity))
  induction m with
  | zero => simp
  | succ m ih =>
    have hP := ascPochhammer_pos m a ha
    have ham : 0 < a + m := by positivity
    have hm : (0 : ℝ) < m + 1 := by positivity
    have hsplit : log ((ascPochhammer ℝ (m + 1)).eval a) - log ((m + 1)! : ℝ) =
        (log ((ascPochhammer ℝ m).eval a) - log (m ! : ℝ)) + log ((a + m) / (m + 1)) := by
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, log_mul hP.ne' ham.ne',
        log_mul (by positivity) (by positivity), log_div ham.ne' hm.ne']
      push_cast
      ring
    rw [hsplit, harmonic_succ]
    calc _ ≤ |log ((ascPochhammer ℝ m).eval a) - log (m ! : ℝ)| + |log ((a + m) / (m + 1))| :=
          abs_add_le _ _
      _ ≤ |a - 1| * (1 + 1 / a) * (harmonic m : ℝ) + |a - 1| * (1 + 1 / a) / (m + 1) :=
          add_le_add ih (abs_log_ratio_le ha m)
      _ = _ := by push_cast; ring

private theorem abs_log_factorial_sub_le (m : ℕ) :
    |log (m ! : ℝ) - (m * log m - m)| ≤ 1 + log m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : m ≠ 0 := hm.ne'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hlogm : 0 ≤ log (m : ℝ) := Real.log_natCast_nonneg m
  have hlow := Stirling.le_log_factorial_stirling hm0
  have h2pi : 0 < log (2 * π) := Real.log_pos (by nlinarith [Real.two_le_pi])
  have hup : log (m ! : ℝ) ≤ m * log m - m + 1 + log m / 2 := by
    have hanti : Stirling.stirlingSeq m ≤ Stirling.stirlingSeq 1 := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
    rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
    have hden : 0 < √(2 * m : ℝ) * (m / exp 1) ^ m := by positivity
    rw [div_le_iff₀ hden] at hanti
    have hlog := Real.log_le_log (by positivity) hanti
    rw [log_mul (by positivity) hden.ne', log_mul (by positivity) (by positivity),
      log_div (by positivity) (by positivity), log_exp, log_sqrt (by positivity),
      log_sqrt (by positivity), log_pow, log_div hmR.ne' (by positivity), log_exp,
      log_mul (by norm_num) hmR.ne'] at hlog
    linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- **Logarithm of a rising factorial.** For `a > 0` and `m : ℕ`, the rising factorial
`a⁽ᵐ⁾ = a (a + 1) ⋯ (a + m - 1)` satisfies
`|log a⁽ᵐ⁾ - (m log m - m)| ≤ (|a - 1| (1 + 1 / a) + 1) (1 + log m)`, where `log 0 = 0`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the Stirling approximation used to derive equation (5). -/
theorem abs_log_ascPochhammer_sub_le {a : ℝ} (ha : 0 < a) (m : ℕ) :
    |log ((ascPochhammer ℝ m).eval a) - (m * log m - m)| ≤
      (|a - 1| * (1 + 1 / a) + 1) * (1 + log m) := by
  have h1 := abs_log_ascPochhammer_sub_log_factorial_le ha m
  have h2 := abs_log_factorial_sub_le m
  calc _ = |(log ((ascPochhammer ℝ m).eval a) - log (m ! : ℝ)) +
        (log (m ! : ℝ) - (m * log m - m))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-- **Log marginal likelihood versus the maximized log-likelihood.** Let `ι` be nonempty and
`αᵢ > 0` for every category `i`. There is a constant `K ≥ 0`, depending only on `α`, such that
for all counts `c` with total `n = ∑ᵢ cᵢ`,
`|log (dirichletMarginal α c) - ∑ᵢ cᵢ log (cᵢ / n)| ≤ K (1 + log n)`, where terms with
`cᵢ = 0` contribute `0`.

Source: L. Burger and E. van Nimwegen, *Disentangling direct from indirect co-evolution of
residues in protein alignments*, PLoS Computational Biology 6 (2010), e1000633,
<https://doi.org/10.1371/journal.pcbi.1000633>, Materials and Methods, "Probabilistic model",
the Stirling approximation used to derive equation (5). -/
theorem exists_abs_log_dirichletMarginal_sub_le [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ K, 0 ≤ K ∧ ∀ c : ι → ℕ,
      |log (dirichletMarginal α c) - ∑ i, (c i : ℝ) * log (c i / ∑ j, (c j : ℝ))| ≤
        K * (1 + log (∑ i, (c i : ℝ))) := by
  set C : ℝ → ℝ := fun a => |a - 1| * (1 + 1 / a) + 1 with hC
  have hC0 : ∀ a, 0 < a → 0 ≤ C a := fun a ha => by simp only [hC]; positivity
  have hS := sum_pos_of_forall_pos hα
  refine ⟨∑ i, C (α i) + C (∑ i, α i),
    add_nonneg (Finset.sum_nonneg fun i _ => hC0 _ (hα i)) (hC0 _ hS), fun c => ?_⟩
  set n : ℕ := ∑ i, c i with hn
  have hnR : (∑ i, (c i : ℝ)) = n := by rw [hn, Nat.cast_sum]
  rw [hnR]
  have hlogn : 0 ≤ log (n : ℝ) := Real.log_natCast_nonneg n
  -- the log marginal likelihood as a sum of log rising factorials
  have hlog : log (dirichletMarginal α c) =
      ∑ i, log ((ascPochhammer ℝ (c i)).eval (α i)) -
        log ((ascPochhammer ℝ n).eval (∑ i, α i)) := by
    rw [dirichletMarginal_eq_prod_ascPochhammer hα,
      log_div (Finset.prod_pos fun i _ => ascPochhammer_pos _ _ (hα i)).ne'
        (ascPochhammer_pos _ _ hS).ne',
      log_prod (fun i _ => (ascPochhammer_pos _ _ (hα i)).ne')]
  -- the maximized log likelihood
  have hmax : ∑ i, (c i : ℝ) * log (c i / n) = ∑ i, (c i : ℝ) * log (c i) - n * log n := by
    have : ∀ i, (c i : ℝ) * log (c i / n) = (c i : ℝ) * log (c i) - (c i : ℝ) * log n := by
      intro i
      rcases Nat.eq_zero_or_pos (c i) with h | h
      · simp [h]
      · have hci : (0 : ℝ) < c i := by exact_mod_cast h
        have hn0 : (0 : ℝ) < n := by
          have : c i ≤ n := Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (mem_univ i)
          exact_mod_cast lt_of_lt_of_le h this
        rw [log_div hci.ne' hn0.ne']
        ring
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_sub_distrib, ← Finset.sum_mul, hnR]
  have hle : ∀ i, log (c i : ℝ) ≤ log n := by
    intro i
    rcases Nat.eq_zero_or_pos (c i) with h | h
    · simp [h, hlogn]
    · exact Real.log_le_log (by exact_mod_cast h)
        (by exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (mem_univ i))
  have hdecomp : log (dirichletMarginal α c) - ∑ i, (c i : ℝ) * log (c i / n) =
      ∑ i, (log ((ascPochhammer ℝ (c i)).eval (α i)) - (c i * log (c i) - c i)) -
        (log ((ascPochhammer ℝ n).eval (∑ i, α i)) - (n * log n - n)) := by
    rw [hlog, hmax, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hnR]
    ring
  rw [hdecomp]
  calc _ ≤ |∑ i, (log ((ascPochhammer ℝ (c i)).eval (α i)) - (c i * log (c i) - c i))| +
        |log ((ascPochhammer ℝ n).eval (∑ i, α i)) - (n * log n - n)| := abs_sub _ _
    _ ≤ ∑ i, |log ((ascPochhammer ℝ (c i)).eval (α i)) - (c i * log (c i) - c i)| +
        |log ((ascPochhammer ℝ n).eval (∑ i, α i)) - (n * log n - n)| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl
    _ ≤ ∑ i, C (α i) * (1 + log n) + C (∑ i, α i) * (1 + log n) := by
          refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (abs_log_ascPochhammer_sub_le hS n)
          exact (abs_log_ascPochhammer_sub_le (hα i) (c i)).trans
            (mul_le_mul_of_nonneg_left (by linarith [hle i]) (hC0 _ (hα i)))
    _ = _ := by rw [← Finset.sum_mul, ← add_mul]

end ProbabilityTheory
