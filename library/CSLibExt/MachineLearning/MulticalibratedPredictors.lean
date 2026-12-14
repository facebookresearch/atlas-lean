/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multicalibrated predictors

Let `D` be a probability law on individuals and binary labels, with measurable predictor and
auditors. A finite-valued predictor `p : X → [0,1]` is `α`-multicalibrated with respect to
a collection `C` of auditors `c : X → [-1,1]` when, for every auditor, the residuals on the
level sets of `p`, each weighted by the auditor, add up in absolute value to at most `α`: the
predictor is multiaccurate with respect to `C` on every level set at once, the errors of the
level sets being added.

The residual of one level is `levelResidual D p c v`, the expectation of
`c x * (y - v) * 1[p x = v]`. It vanishes at a value `p` does not take, so the sum over any
finite set of levels holding every value of `p` is the same (`sum_levelResidual_congr`), and
`Multicalibrated D p levels C α` asks for that set to hold every value of `p` and for the sum
to be at most `α`.

Three comparisons are proved here. When level masses sum to one, bounding each absolute
residual by `α` times its mass gives the summed bound (`multicalibrated_of_relative`). The
summed bound gives relative error at most `α/η` on every level of mass at least `η > 0`
(`relative_le_of_multicalibrated`, via `abs_levelResidual_le_of_multicalibrated`). The sum and
its largest summand are within a factor of the number of levels (`abs_levelResidual_le_sum`,
`sum_le_card_nsmul`).

## References

* U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration: Calibration
  for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513v2,
  Definitions 2.2 and 2.6.
* P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS (2022),
  arXiv:2109.05389, the section "Multicalibration via covariance".
-/

@[expose] public section

open MeasureTheory

namespace Cslib.MachineLearning

variable {X : Type*} [MeasurableSpace X]

/-- **The residual of one level set.** For a measure `D` on pairs of an individual and a
binary label, real-valued functions `p` and `c` on individuals and a real number `v`, the
integral of `c x * (y - v) * 1[p x = v]` under `D`, with `false` and `true` read as the real
numbers zero and one. For a predictor `p` with values in `[0,1]` and an auditor `c` with
values in `[-1,1]`, this is the residual on the level set of `v`, weighted by the auditor and
left unnormalized, so that it carries the mass of that level set. Lean gives a non-integrable
integrand the integral `0`.

Source: U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration:
Calibration for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513v2,
Definitions 2.2 and 2.6, which bound such a residual on each level set relative to its size;
P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS (2022),
arXiv:2109.05389, the section "Multicalibration via covariance". -/
noncomputable def levelResidual (D : Measure (X × Bool)) (p c : X → ℝ) (v : ℝ) : ℝ :=
  ∫ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - v) * (if p z.1 = v then 1 else 0) ∂D

/-- **Multicalibrated predictors.** For a measure `D` on pairs of an individual and a binary
label, real-valued functions `p` and `c` on individuals, a finite set `levels` of reals and
real numbers `α`, the predicate holds when every value of `p` lies in `levels` and, for every
`c` in `C`, the absolute level residuals over `levels` add up to at most `α`.

For a probability law `D`, a measurable predictor `p` valued in `[0,1]` and measurable auditors
valued in `[-1,1]`, this is `α`-multicalibration with respect to `C`. An unused level contributes
nothing (`levelResidual_eq_zero`), so the predicate does not depend on which finite set holding the
values of `p` is used (`multicalibrated_congr`). Binary labels are `Bool`, as in
`Cslib.MachineLearning.multiaccuracyPredicate`.

Source: P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS
(2022), arXiv:2109.05389, the section "Multicalibration via covariance", which bounds the
expected absolute covariance of a partition whose predictor gives each part the mean label of
that part;
U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration: Calibration
for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513v2, Definitions
2.2 and 2.6, which bound each level set relative to its size. The sum against the predicted
value `v`, for any predictor taking finitely many values, is introduced here. -/
def Multicalibrated (D : Measure (X × Bool)) (p : X → ℝ) (levels : Finset ℝ)
    (C : Set (X → ℝ)) (α : ℝ) : Prop :=
  (∀ x, p x ∈ levels) ∧ ∀ c ∈ C, ∑ v ∈ levels, |levelResidual D p c v| ≤ α

/-- **A value the predictor does not take has level residual zero.** For every measure `D` on
pairs of an individual and a binary label, functions `p` and `c` on individuals and real `v`
outside the range of `p`, the level residual of `v` is zero.

Source: derived here. -/
theorem levelResidual_eq_zero {D : Measure (X × Bool)} {p c : X → ℝ} {v : ℝ}
    (hv : v ∉ Set.range p) : levelResidual D p c v = 0 := by
  have h : ∀ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - v) * (if p z.1 = v then 1 else 0) = 0 := by
    intro z
    have hne : p z.1 ≠ v := fun h => hv ⟨z.1, h⟩
    simp [hne]
  simp [levelResidual, h]

/-- **The summed level residuals do not depend on the set of levels.** For a measure `D`, a
function `p` and a function `c` on individuals, any two finite sets of reals that both contain
every value of `p` give the same sum of absolute level residuals.

Source: derived here. -/
theorem sum_levelResidual_congr {D : Measure (X × Bool)} {p c : X → ℝ}
    {levels levels' : Finset ℝ} (h : ∀ x, p x ∈ levels) (h' : ∀ x, p x ∈ levels') :
    ∑ v ∈ levels, |levelResidual D p c v| = ∑ v ∈ levels', |levelResidual D p c v| := by
  have key : ∀ s t : Finset ℝ, (∀ x, p x ∈ t) →
      ∑ v ∈ s, |levelResidual D p c v| = ∑ v ∈ s ∩ t, |levelResidual D p c v| := by
    intro s t ht
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hnot => ?_).symm
    have hrange : v ∉ Set.range p := by
      rintro ⟨x, rfl⟩
      exact hnot (Finset.mem_inter.2 ⟨hv, ht x⟩)
    simp [levelResidual_eq_zero hrange]
  rw [key levels levels' h', key levels' levels h, Finset.inter_comm]

/-- **Multicalibration does not depend on the set of levels.** For two finite sets of reals
that both contain every value of `p`, the multicalibration predicates at those two sets are
equivalent.

Source: derived here. -/
theorem multicalibrated_congr {D : Measure (X × Bool)} {p : X → ℝ} {levels levels' : Finset ℝ}
    {C : Set (X → ℝ)} {α : ℝ} (h : ∀ x, p x ∈ levels) (h' : ∀ x, p x ∈ levels') :
    Multicalibrated D p levels C α ↔ Multicalibrated D p levels' C α :=
  and_congr (iff_of_true h h') <| forall₂_congr fun c _ => by
    rw [sum_levelResidual_congr (c := c) h h']

/-- **The mass of a level set.** For a measure `D` on pairs of an individual and a binary label
and a function `p` on individuals, take the measure of the set of pairs whose
individual satisfies `p x = v` and convert it to a real number, sending infinite mass to zero.
For a probability law and measurable `p`, this is the
probability that `p` takes the value `v`.

Source: introduced here. -/
noncomputable def levelMass (D : Measure (X × Bool)) (p : X → ℝ) (v : ℝ) : ℝ :=
  D.real {z : X × Bool | p z.1 = v}

/-- **A relative per-level bound implies the summed bound.** If every value of `p` lies in the
finite set `levels`, the level masses over `levels` add up to one, and for every `c` in `C` and
every `v` in `levels` the absolute level residual of `v` is at most `α` times the level mass of
`v`, then `p` is `α`-multicalibrated with respect to `C` over `levels`.

Source: derived here. -/
theorem multicalibrated_of_relative {D : Measure (X × Bool)} {p : X → ℝ} {levels : Finset ℝ}
    {C : Set (X → ℝ)} {α : ℝ} (hp : ∀ x, p x ∈ levels)
    (hmass : ∑ v ∈ levels, levelMass D p v = 1)
    (hrel : ∀ c ∈ C, ∀ v ∈ levels, |levelResidual D p c v| ≤ α * levelMass D p v) :
    Multicalibrated D p levels C α := by
  refine ⟨hp, fun c hc => ?_⟩
  calc ∑ v ∈ levels, |levelResidual D p c v|
      ≤ ∑ v ∈ levels, α * levelMass D p v := Finset.sum_le_sum (hrel c hc)
    _ = α := by rw [← Finset.mul_sum, hmass, mul_one]

/-- **Multicalibration bounds each level residual.** If `p` is `α`-multicalibrated with respect
to `C` over the finite set `levels`, then for every `c` in `C` and every `v` in `levels` the
absolute level residual of `v` is at most `α`.

Source: derived here. -/
theorem abs_levelResidual_le_of_multicalibrated {D : Measure (X × Bool)} {p : X → ℝ}
    {levels : Finset ℝ} {C : Set (X → ℝ)} {α : ℝ} (h : Multicalibrated D p levels C α)
    {c : X → ℝ} (hc : c ∈ C) {v : ℝ} (hv : v ∈ levels) : |levelResidual D p c v| ≤ α := by
  refine le_trans ?_ (h.2 c hc)
  exact Finset.single_le_sum (f := fun w => |levelResidual D p c w|)
    (fun _ _ => abs_nonneg _) hv

/-- **A relative bound above a mass cutoff.** If `p` is `α`-multicalibrated with respect to `C`
over the finite set `levels`, `c` is in `C`, `v` is in `levels` and the level mass of `v` is at
least `η > 0`, then the absolute level residual of `v` divided by that mass is at most
`α / η`.

Source: derived here. -/
theorem relative_le_of_multicalibrated {D : Measure (X × Bool)} {p : X → ℝ} {levels : Finset ℝ}
    {C : Set (X → ℝ)} {α η : ℝ} (h : Multicalibrated D p levels C α) {c : X → ℝ} (hc : c ∈ C)
    {v : ℝ} (hv : v ∈ levels) (hη : 0 < η) (hmass : η ≤ levelMass D p v) :
    |levelResidual D p c v| / levelMass D p v ≤ α / η := by
  have hres := abs_levelResidual_le_of_multicalibrated h hc hv
  have hmass0 : 0 < levelMass D p v := lt_of_lt_of_le hη hmass
  have hα : 0 ≤ α := le_trans (abs_nonneg _) hres
  calc |levelResidual D p c v| / levelMass D p v ≤ α / levelMass D p v := by
        gcongr
    _ ≤ α / η := by gcongr

/-- **Each level residual is at most the sum.** For every `v` in a finite set of levels, the
absolute level residual of `v` is at most the sum of the absolute level residuals over that
set.

Source: derived here. -/
theorem abs_levelResidual_le_sum {D : Measure (X × Bool)} {p c : X → ℝ} {levels : Finset ℝ}
    {v : ℝ} (hv : v ∈ levels) :
    |levelResidual D p c v| ≤ ∑ w ∈ levels, |levelResidual D p c w| :=
  Finset.single_le_sum (f := fun w => |levelResidual D p c w|) (fun _ _ => abs_nonneg _) hv

/-- **A common bound on the level residuals bounds their sum.** If every absolute level
residual over a finite set of levels is at most `m`, their sum is at most the number of levels
times `m`.

Source: derived here. -/
theorem sum_le_card_nsmul {D : Measure (X × Bool)} {p c : X → ℝ} {levels : Finset ℝ} {m : ℝ}
    (hm : ∀ v ∈ levels, |levelResidual D p c v| ≤ m) :
    ∑ v ∈ levels, |levelResidual D p c v| ≤ levels.card • m :=
  Finset.sum_le_card_nsmul _ _ _ hm

end Cslib.MachineLearning
