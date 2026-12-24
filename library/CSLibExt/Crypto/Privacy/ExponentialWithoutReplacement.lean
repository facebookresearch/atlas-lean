/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Crypto.Privacy.Exponential

/-!
# The exponential mechanism drawn repeatedly without replacement

Running the exponential mechanism `m` times on a finite range, each time among the outputs not
drawn before, releases an ordered list of `m` distinct outputs. If `ε ≥ 0`, `Δ > 0` and the
utility has sensitivity at most `Δ`, the list is `m ε`-differentially private.

## Main results

* `expMechWithoutReplacement_differentiallyPrivate`: if `ε ≥ 0`, `Δ > 0` and the utility has
  sensitivity at most `Δ`, then `m` draws without replacement are `m ε`-differentially private.
* `isProbabilityMeasure_expMechWithoutReplacement`: if `m` is at most the size of the range, the
  `m` draws define a probability measure on lists of outputs.

## Implementation notes

The draws use the weights `expMechWeight` of `CSLibExt.Crypto.Privacy.Exponential`. The measure
`expMechWithoutReplacement`, its lemma `expMechWithoutReplacement_apply` and the proof of
`expMechWithoutReplacement_differentiallyPrivate` follow `expMechanism`, `expMechanism_apply` and
`expMechanism_differentiallyPrivate` of that module.

## References

* S. Simmons and B. Berger, "Realizing privacy preserving genome-wide association studies",
  Bioinformatics 32 (2016), 1293–1300, Algorithm 1, https://doi.org/10.1093/bioinformatics/btw009.
-/

public section

open MeasureTheory

namespace Cslib.Crypto.Privacy

variable {X R : Type*}

/- One draw among the remaining outputs: `expMechProb_le_exp_mul` on the range `A`. -/
private theorem expMechWeight_div_sum_le_exp_mul {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → R → ℝ}
    {x y : X} (hu : ∀ r, |u x r - u y r| ≤ Δ) {A : Finset R} {r : R} (hr : r ∈ A) :
    expMechWeight ε Δ u x r / (∑ r' ∈ A, expMechWeight ε Δ u x r') ≤
      Real.exp ε * (expMechWeight ε Δ u y r / (∑ r' ∈ A, expMechWeight ε Δ u y r')) := by
  have : Nonempty A := ⟨⟨r, hr⟩⟩
  have h := expMechProb_le_exp_mul (R := A) hε hΔ (u := fun z a ↦ u z a) (x := x) (y := y)
    (fun a ↦ hu a) ⟨r, hr⟩
  have e (z : X) : expMechProb ε Δ (fun z (a : A) ↦ u z a) z ⟨r, hr⟩ =
      expMechWeight ε Δ u z r / (∑ r' ∈ A, expMechWeight ε Δ u z r') := by
    simp only [expMechProb, expMechWeight]
    congr 1
    exact Finset.sum_coe_sort A fun r' ↦ Real.exp (ε * u z r' / (2 * Δ))
  rwa [e x, e y] at h

variable [DecidableEq R]

/-- **Ordered-draw weight without replacement.** `orderedDrawProb w A l` is `1` for the
empty list, and for `r :: l` it is `w r / ∑ r' ∈ A, w r'` times `orderedDrawProb w (A.erase r) l`
if `r ∈ A`, and `0` otherwise. For positive weights `w`, this is the probability of drawing the
outputs of `l`, in this order, from the finite set `A` when each draw picks an output not drawn
before with probability proportional to its weight.

Source: S. Simmons and B. Berger, *Realizing privacy preserving genome-wide association studies*,
Bioinformatics 32 (2016), 1293–1300, Algorithm 1 (choosing without replacement with probabilities
proportional to weights). -/
noncomputable def orderedDrawProb (w : R → ℝ) : Finset R → List R → ℝ
  | _, [] => 1
  | A, r :: l => if r ∈ A then w r / (∑ r' ∈ A, w r') * orderedDrawProb w (A.erase r) l else 0

-- Unfolds `orderedDrawProb` on the empty list.
theorem orderedDrawProb_nil (w : R → ℝ) (A : Finset R) : orderedDrawProb w A [] = 1 := by
  rw [orderedDrawProb]

-- Unfolds `orderedDrawProb` on a nonempty list.
theorem orderedDrawProb_cons (w : R → ℝ) (A : Finset R) (r : R) (l : List R) :
    orderedDrawProb w A (r :: l) =
      if r ∈ A then w r / (∑ r' ∈ A, w r') * orderedDrawProb w (A.erase r) l else 0 := by
  rw [orderedDrawProb]

/-- **Ordered draws have nonnegative value.** For nonnegative weights `w`, `orderedDrawProb w A l`
is nonnegative.

Source: derived here. -/
theorem orderedDrawProb_nonneg {w : R → ℝ} (hw : ∀ r, 0 ≤ w r) :
    ∀ (A : Finset R) (l : List R), 0 ≤ orderedDrawProb w A l
  | _, [] => by simp [orderedDrawProb]
  | A, r :: l => by
    simp only [orderedDrawProb]
    split_ifs
    · exact mul_nonneg (div_nonneg (hw r) (Finset.sum_nonneg fun r' _ ↦ hw r'))
        (orderedDrawProb_nonneg hw _ l)
    · exact le_rfl

/-- **Ordered draws on neighbouring databases.** Let `ε ≥ 0`, `Δ > 0` and `|u(x, r) - u(y, r)| ≤ Δ`
for all `r`, and use the weights `exp (ε u(·, r) / (2 Δ))` of the exponential mechanism
(`expMechWeight`). Then the value of `orderedDrawProb` at the list `l` and the set `A` on `x` is at
most `exp ε ^ |l|` times its value on `y`.

Source: derived here. -/
theorem orderedDrawProb_le_exp_pow_mul {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → R → ℝ} {x y : X}
    (hu : ∀ r, |u x r - u y r| ≤ Δ) :
    ∀ (A : Finset R) (l : List R), orderedDrawProb (expMechWeight ε Δ u x) A l ≤
      Real.exp ε ^ l.length * orderedDrawProb (expMechWeight ε Δ u y) A l
  | _, [] => by simp [orderedDrawProb]
  | A, r :: l => by
    simp only [orderedDrawProb, List.length_cons]
    split_ifs with hr
    · have hx : 0 ≤ orderedDrawProb (expMechWeight ε Δ u x) (A.erase r) l :=
        orderedDrawProb_nonneg (fun _ ↦ (Real.exp_pos _).le) _ l
      have hy : 0 ≤ Real.exp ε * (expMechWeight ε Δ u y r /
          (∑ r' ∈ A, expMechWeight ε Δ u y r')) :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le
          (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
      calc expMechWeight ε Δ u x r / (∑ r' ∈ A, expMechWeight ε Δ u x r') *
            orderedDrawProb (expMechWeight ε Δ u x) (A.erase r) l
          ≤ (Real.exp ε * (expMechWeight ε Δ u y r / (∑ r' ∈ A, expMechWeight ε Δ u y r'))) *
            (Real.exp ε ^ l.length * orderedDrawProb (expMechWeight ε Δ u y) (A.erase r) l) :=
            mul_le_mul (expMechWeight_div_sum_le_exp_mul hε hΔ hu hr)
              (orderedDrawProb_le_exp_pow_mul hε hΔ hu (A.erase r) l) hx hy
        _ = Real.exp ε ^ (l.length + 1) *
            (expMechWeight ε Δ u y r / (∑ r' ∈ A, expMechWeight ε Δ u y r') *
              orderedDrawProb (expMechWeight ε Δ u y) (A.erase r) l) := by
            rw [pow_succ]
            ring
    · simp

variable [Fintype R]

/-- **Exponential mechanism without replacement.** On database `x`, draw `m` outputs from the
finite range `R` one after the other, each among the outputs not drawn before, with probability
proportional to `exp (ε u(x, r) / (2 Δ))` (the weight `expMechWeight` of the exponential
mechanism), and release them in order as `s : Fin m → R`. The list `s` gets the mass
`orderedDrawProb (expMechWeight ε Δ u x) univ (List.ofFn s)`, which is `0` unless the entries of
`s` are distinct. If `m` exceeds the size of `R` there is no such list and the measure is `0`; for
`m = 0` it is the unit mass on the empty list.

Source: introduced here; Algorithm 1 of S. Simmons and B. Berger, *Realizing privacy preserving
genome-wide association studies*, Bioinformatics 32 (2016), 1293–1300, draws this way, with the
neighbor distance as utility, parameter `ε / m` and `Δ = 1`. -/
noncomputable def expMechWithoutReplacement [MeasurableSpace R] (ε Δ : ℝ) (m : ℕ)
    (u : X → R → ℝ) (x : X) : Measure (Fin m → R) :=
  ∑ s : Fin m → R, ENNReal.ofReal
    (orderedDrawProb (expMechWeight ε Δ u x) Finset.univ (List.ofFn s)) • Measure.dirac s

/-- **The draws exhaust the probability.** If the weights are positive and `m` is at most the size
of `A`, the values `orderedDrawProb w A (List.ofFn s)` over the lists `s : Fin m → R` add up to
`1`.

Source: derived here. -/
theorem sum_orderedDrawProb_eq_one {w : R → ℝ} (hw : ∀ r, 0 < w r) :
    ∀ (m : ℕ) (A : Finset R), m ≤ A.card → ∑ s : Fin m → R, orderedDrawProb w A (List.ofFn s) = 1
  | 0, A, _ => by simp [orderedDrawProb]
  | m + 1, A, hm => by
    have hsum : 0 < ∑ r' ∈ A, w r' :=
      Finset.sum_pos (fun r' _ ↦ hw r') (Finset.card_pos.mp (by omega))
    have step (r : R) : ∑ t : Fin m → R, orderedDrawProb w A (List.ofFn (Fin.cons r t)) =
        if r ∈ A then w r / (∑ r' ∈ A, w r') else 0 := by
      simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, orderedDrawProb]
      by_cases hr : r ∈ A
      · simp only [hr, ↓reduceIte]
        rw [← Finset.mul_sum, sum_orderedDrawProb_eq_one hw m (A.erase r)
          (by rw [Finset.card_erase_of_mem hr]; omega), mul_one]
      · simp [hr]
    rw [← (Fin.consEquiv fun _ ↦ R).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, step]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
      div_self hsum.ne']

variable [MeasurableSpace R] [MeasurableSingletonClass R]

/-- **Events under the draws without replacement.** The `m` draws give a set `S` of lists the total
mass of its elements.

Source: derived here. -/
theorem expMechWithoutReplacement_apply (ε Δ : ℝ) (m : ℕ) (u : X → R → ℝ) (x : X)
    (S : Set (Fin m → R)) :
    expMechWithoutReplacement ε Δ m u x S = ENNReal.ofReal (∑ s, S.indicator
      (fun s ↦ orderedDrawProb (expMechWeight ε Δ u x) Finset.univ (List.ofFn s)) s) := by
  have hnonneg (s : Fin m → R) :
      0 ≤ orderedDrawProb (expMechWeight ε Δ u x) Finset.univ (List.ofFn s) :=
    orderedDrawProb_nonneg (fun _ ↦ (Real.exp_pos _).le) _ _
  rw [expMechWithoutReplacement, FunLike.coe_sum, Finset.sum_apply,
    ENNReal.ofReal_sum_of_nonneg
      (f := S.indicator fun s ↦ orderedDrawProb (expMechWeight ε Δ u x) Finset.univ (List.ofFn s))
      fun s _ ↦ Set.indicator_nonneg (fun s _ ↦ hnonneg s) s]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply, smul_eq_mul]
  by_cases hs : s ∈ S <;> simp [hs]

/-- **The exponential mechanism without replacement is differentially private.** If `ε ≥ 0`,
`Δ > 0` and `|u(x, r) - u(y, r)| ≤ Δ` for all `r` whenever `Adj x y` (`Δ` bounds the sensitivity
of `u`), then releasing `m` draws of the exponential mechanism without replacement is
`m ε`-differentially private.

Source: derived here. -/
theorem expMechWithoutReplacement_differentiallyPrivate {Adj : X → X → Prop} {ε Δ : ℝ}
    (hε : 0 ≤ ε) (hΔ : 0 < Δ) {u : X → R → ℝ}
    (hu : ∀ ⦃x y⦄, Adj x y → ∀ r, |u x r - u y r| ≤ Δ) (m : ℕ) :
    DifferentiallyPrivate Adj (expMechWithoutReplacement ε Δ m u) (m * ε) 0 := by
  -- Each draw among the outputs left satisfies `expMechProb_le_exp_mul`, and the bounds multiply
  -- over the `m` draws (`orderedDrawProb_le_exp_pow_mul`).
  intro x y hxy S _
  rw [add_zero, expMechWithoutReplacement_apply, expMechWithoutReplacement_apply,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : s ∈ S
  · simpa [hs, Real.exp_nat_mul] using
      orderedDrawProb_le_exp_pow_mul hε hΔ (hu hxy) Finset.univ (List.ofFn s)
  · simp [hs]

/-- **The draws without replacement form a probability measure.** If `m` is at most the size of
`R`, the `m` draws of the exponential mechanism without replacement define a probability measure on
the lists `Fin m → R`.

Source: derived here. -/
theorem isProbabilityMeasure_expMechWithoutReplacement (ε Δ : ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card R) (u : X → R → ℝ) (x : X) :
    IsProbabilityMeasure (expMechWithoutReplacement ε Δ m u x) := by
  constructor
  rw [expMechWithoutReplacement_apply]
  simp only [Set.indicator_univ]
  rw [sum_orderedDrawProb_eq_one (w := expMechWeight ε Δ u x) (fun r ↦ Real.exp_pos _) m Finset.univ
    (by simpa using hm), ENNReal.ofReal_one]

end Cslib.Crypto.Privacy
