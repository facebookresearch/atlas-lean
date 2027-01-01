/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.TwoTypeGaltonWatsonAntibiotic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import MathlibExt.Analysis.Calculus.IntervalInverseDerivative
import MathlibExt.Analysis.Convex.FinsetSum
import MathlibExt.Probability.CompoundSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.Process.Basic

/-!
# Mean total cell count in the antibiotic-killing branching model

For the two-type Galton–Watson model of antibiotic killing
(`two_type_galton_watson_antibiotic_model`), `mean_total_cell_count` computes the expected live,
dead and total counts after `n` generations from one live cell. The expected total count from one
live cell is written `μₙ`; from `x₀` live cells it is `x₀ μₙ`. The bounds and the inverse concern
`μₙ`. At a fixed offspring mean `m` the bounds are sharp: for every `m ∈ [0, 2]` there are models
that attain them. When no cell survives without dividing (`p₁ = 0`) and `n ≥ 1`, `μₙ` is a strictly
increasing function of `m` with a continuous inverse, which is continuously differentiable away
from its two end points.

The live count of generation `n` is independent of the whole row `(offspring n i)ᵢ` of offspring
pairs, so the mean of a compound sum (`MathlibExt.Probability.compoundSum_moments`) gives one-step
recursions for the expected live and dead counts. With `s = 1 + m + ⋯ + m ^ (n - 1)`, the expected
total count from one live cell is `μₙ = m ^ n + p₀ s = 1 + p₂ s`. As `p₂ ≤ m / 2`, with equality for
`p₁ = 0`, it is at most `1 + (m / 2) s`. For `n ≥ 1` this bound is a polynomial in `m` with
derivative at least `1 / 2` on `[0, 2]`, so the library's results on inverses between intervals
apply to it (`Real.contDiffOn_inverse_interval`).

## References

* [A. Bogdanov, P. Kevei, M. Szalai and D. Virok, *Stochastic Modeling of In Vitro Bactericidal
  Potency* (Sections 2 and 3)][bogdanov2022potency]
-/

public section

namespace Domains.Biology.Biophysics.TwoTypeGaltonWatsonAntibiotic

open MeasureTheory ProbabilityTheory Set MathlibExt.Probability
open WantedExt.Biology.TwoTypeGaltonWatsonAntibioticWanted

/-! ### Expected live, dead and total counts -/

section Expectations

-- The live and dead counts as a function of the whole array of offspring pairs.
private def cells (x₀ : ℕ) (z : ℕ × ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (x₀, 0)
  | n + 1 => (∑ i ∈ Finset.range (cells x₀ z n).1, (z (n, i)).1,
      (cells x₀ z n).2 + ∑ i ∈ Finset.range (cells x₀ z n).1, (z (n, i)).2)

private theorem measurable_cells (x₀ n : ℕ) : Measurable fun z => cells x₀ z n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable fun q : (ℕ × ℕ) × (ℕ × ℕ → ℕ × ℕ) =>
        (∑ i ∈ Finset.range q.1.1, (q.2 (n, i)).1,
          q.1.2 + ∑ i ∈ Finset.range q.1.1, (q.2 (n, i)).2) :=
      measurable_from_prod_countable_right fun q => by
        dsimp only
        fun_prop
    exact h.comp (ih.prodMk measurable_id)

-- Generation `n` depends only on the offspring of the generations before it.
private theorem cells_congr {x₀ n : ℕ} {z z' : ℕ × ℕ → ℕ × ℕ}
    (h : ∀ j : ℕ × ℕ, j.1 < n → z j = z' j) : cells x₀ z n = cells x₀ z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cells, ih fun j hj => h j (hj.trans n.lt_succ_self),
      fun i => h (n, i) n.lt_succ_self]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {offspring : ℕ → ℕ → Ω → ℕ × ℕ} {x₀ : ℕ} {c p₀ p₁ p₂ α β : ℝ}
  (D : ModelData P offspring x₀ c p₀ p₁ p₂ α β)

private theorem population_eq_cells (n : ℕ) (ω : Ω) :
    D.population n ω = cells x₀ (fun j => offspring j.1 j.2 ω) n := by
  induction n with
  | zero => exact D.initial ω
  | succ n ih =>
    exact Prod.ext (by rw [D.live_step, ih]; rfl) (by rw [D.dead_step, ih]; rfl)

variable (hlaw : ∀ n i, HasLaw (offspring n i)
    (ENNReal.ofReal p₀ • Measure.dirac (0, 1) +
      ENNReal.ofReal p₁ • Measure.dirac (1, 0) +
      ENNReal.ofReal p₂ • Measure.dirac (2, 0)) P)
  (hind : iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P)

include hlaw hind

-- The live count of generation `n` is independent of the whole row `(offspring n i)ᵢ`, which is
-- given for every index `i`, not only for the live cells.
private theorem indepFun_live (n : ℕ) :
    IndepFun (fun ω => (D.population n ω).1) (fun ω i => offspring n i ω) P := by
  classical
  have hi := hind.indepFun_set₀ (I := {j | j.1 < n}) (J := {j | j.1 = n})
    (disjoint_left.2 fun j (hj : j.1 < n) hj' => hj.ne hj') fun j => (hlaw j.1 j.2).aemeasurable
  -- Extend an array of earlier offspring pairs by zero.
  let ext (z : {j : ℕ × ℕ | j.1 < n} → ℕ × ℕ) (j : ℕ × ℕ) : ℕ × ℕ :=
    if h : j.1 < n then z ⟨j, h⟩ else 0
  have hext : Measurable ext := Measurable.of_eval fun j => by
    by_cases h : j.1 < n
    · simpa only [ext, h, dite_true] using measurable_pi_apply _
    · simpa only [ext, h, dite_false] using measurable_const
  have hrow : Measurable fun (z : {j : ℕ × ℕ | j.1 = n} → ℕ × ℕ) (i : ℕ) => z ⟨(n, i), rfl⟩ :=
    Measurable.of_eval fun i => measurable_pi_apply _
  exact (hi.comp ((measurable_cells x₀ n).comp hext).fst hrow).congr (.of_forall fun ω =>
    congrArg Prod.fst ((cells_congr fun j hj => by simp only [ext, hj, dite_true]).trans
      (population_eq_cells D n ω).symm)) .rfl

variable [IsProbabilityMeasure P]

-- A sum over the live cells of generation `n` of a function of their offspring pairs has mean the
-- expected live count times the mean of one summand.
private theorem sum_moments (n : ℕ) (hN : MemLp (fun ω => ((D.population n ω).1 : ℝ)) 2 P)
    (g : ℕ × ℕ → ℝ) :
    MemLp (fun ω => ∑ i ∈ Finset.range (D.population n ω).1, g (offspring n i ω)) 2 P ∧
      ∫ ω, ∑ i ∈ Finset.range (D.population n ω).1, g (offspring n i ω) ∂P =
        (∫ ω, ((D.population n ω).1 : ℝ) ∂P) * ∫ ω, g (offspring n 0 ω) ∂P := by
  have hg : Measurable g := measurable_of_countable g
  have hN' : AEMeasurable (fun ω => (D.population n ω).1) P := by
    simp only [population_eq_cells D]
    exact ((measurable_cells x₀ n).comp_aemeasurable
      (AEMeasurable.of_eval fun j : ℕ × ℕ => (hlaw j.1 j.2).aemeasurable)).fst
  have hdirac (r : ℝ) (a : ℕ × ℕ) : MemLp g 2 (ENNReal.ofReal r • Measure.dirac a) :=
    (memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h := compoundSum_moments (X := fun i ω => g (offspring n i ω)) hN' hN
    ((hlaw n 0).memLp_fun_comp (((hdirac _ _).add_measure (hdirac _ _)).add_measure (hdirac _ _)))
    ((hind.precomp (Prod.mk_right_injective n)).comp (fun _ => g) fun _ => hg)
    (fun i => ((hlaw n i).identDistrib (hlaw n 0)).comp hg)
    ((indepFun_live D hlaw hind n).comp measurable_id
      (Measurable.of_eval fun i => hg.comp (measurable_pi_apply i)))
  exact ⟨h.1, h.2.1⟩

private theorem live_moments (n : ℕ) :
    MemLp (fun ω => ((D.population n ω).1 : ℝ)) 2 P ∧
      ∫ ω, ((D.population n ω).1 : ℝ) ∂P = x₀ * D.offspringMean ^ n := by
  induction n with
  | zero => simpa [D.initial] using memLp_const (x₀ : ℝ)
  | succ n ih =>
    have h := sum_moments D hlaw hind n ih.1 fun x => (x.1 : ℝ)
    simp only [D.live_step, Nat.cast_sum]
    refine ⟨h.1, h.2.trans ?_⟩
    rw [ih.2, D.mean_integral, pow_succ, mul_assoc]

private theorem dead_moments (n : ℕ) :
    MemLp (fun ω => ((D.population n ω).2 : ℝ)) 2 P ∧
      ∫ ω, ((D.population n ω).2 : ℝ) ∂P =
        x₀ * (p₀ * ∑ k ∈ Finset.range n, D.offspringMean ^ k) := by
  induction n with
  | zero => simp [D.initial]
  | succ n ih =>
    obtain ⟨hX, hX'⟩ := live_moments D hlaw hind n
    have h := sum_moments D hlaw hind n hX fun x => (x.2 : ℝ)
    simp only [D.dead_step, Nat.cast_add, Nat.cast_sum]
    refine ⟨ih.1.add h.1, ?_⟩
    rw [integral_add (ih.1.integrable one_le_two) (h.1.integrable one_le_two), ih.2, h.2, hX',
      D.dead_mean_integral, Finset.sum_range_succ]
    ring

private theorem total_moments (n : ℕ) :
    Integrable (fun ω => (D.totalCount n ω : ℝ)) P ∧
      ∫ ω, (D.totalCount n ω : ℝ) ∂P =
        x₀ * (D.offspringMean ^ n + p₀ * ∑ k ∈ Finset.range n, D.offspringMean ^ k) := by
  obtain ⟨hX, hX'⟩ := live_moments D hlaw hind n
  obtain ⟨hY, hY'⟩ := dead_moments D hlaw hind n
  have hX := hX.integrable one_le_two
  have hY := hY.integrable one_le_two
  simp only [D.total_count_eq, Nat.cast_add]
  exact ⟨hX.add hY, by rw [integral_add hX hY, hX', hY', mul_add]⟩

end Expectations

-- Independent offspring pairs exist for every probability vector.
private theorem exists_offspring {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (offspring : ℕ → ℕ → Ω → ℕ × ℕ),
      (∀ n i, HasLaw (offspring n i)
        (ENNReal.ofReal p₀ • Measure.dirac (0, 1) +
          ENNReal.ofReal p₁ • Measure.dirac (1, 0) +
          ENNReal.ofReal p₂ • Measure.dirac (2, 0)) P) ∧
        iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P := by
  let law : Measure (ℕ × ℕ) := ENNReal.ofReal p₀ • Measure.dirac (0, 1) +
    ENNReal.ofReal p₁ • Measure.dirac (1, 0) + ENNReal.ofReal p₂ • Measure.dirac (2, 0)
  have : IsProbabilityMeasure law :=
    ⟨by simp [law, ← ENNReal.ofReal_add, hp₀, hp₁, hp₂, add_nonneg, hsum]⟩
  obtain ⟨Ω, _, P, ξ, -, hlaw, hind, hP⟩ := exists_iid (ℕ × ℕ) law
  exact ⟨Ω, _, P, hP, fun n i => ξ (n, i), fun n i => hlaw (n, i), hind⟩

/-! ### The expected total count from one live cell as a function of `m` when `p₁ = 0` -/

section Curve

-- The expected total count after `n` generations from one live cell at offspring mean `x`, when
-- `p₁ = 0`.
private noncomputable abbrev curve (n : ℕ) (x : ℝ) : ℝ := 1 + 1 / 2 * ∑ k ∈ Finset.Icc 1 n, x ^ k

-- Its derivative.
private noncomputable abbrev curveDeriv (n : ℕ) (x : ℝ) : ℝ :=
  1 / 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * x ^ (k - 1)

private theorem curve_eq (n : ℕ) (x : ℝ) :
    curve n x = 1 + x / 2 * ∑ k ∈ Finset.range n, x ^ k := by
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    simp only [curve] at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    linear_combination ih

private theorem curve_of_ne_one (n : ℕ) {x : ℝ} (hx : x ≠ 1) :
    curve n x = 1 + x * (x ^ n - 1) / (2 * (x - 1)) := by
  rw [curve_eq, geom_sum_eq hx, div_mul_div_comm]

private theorem curve_one (n : ℕ) : curve n 1 = 1 + n / 2 := by
  simp [curve_eq, div_eq_inv_mul]

-- The three closed forms in which the upper bound is stated.
private theorem curve_closed (n : ℕ) (x : ℝ) :
    (1 < x → curve n x = 1 + x * (x ^ n - 1) / (2 * (x - 1))) ∧
      (x = 1 → curve n x = 1 + n / 2) ∧
      (x < 1 → curve n x = 1 + x * (1 - x ^ n) / (2 * (1 - x))) := by
  refine ⟨fun h => curve_of_ne_one n h.ne', fun h => h ▸ curve_one n, fun h => ?_⟩
  rw [curve_of_ne_one n h.ne, ← neg_div_neg_eq]
  ring_nf

private theorem curve_zero (n : ℕ) : curve n 0 = 1 := by simp [curve_eq]

private theorem curve_two (n : ℕ) : curve n 2 = 2 ^ n := by
  rw [curve_of_ne_one n (by norm_num)]
  ring

private theorem contDiff_curve (n : ℕ) (r : WithTop ℕ∞) : ContDiff ℝ r (curve n) := by
  unfold curve
  fun_prop

private theorem hasDerivAt_curve (n : ℕ) (x : ℝ) : HasDerivAt (curve n) (curveDeriv n x) x :=
  ((HasDerivAt.fun_sum fun k _ => hasDerivAt_pow k x).const_mul (1 / 2)).const_add 1

private theorem convexOn_curve (n : ℕ) : ConvexOn ℝ (Icc 0 2) (curve n) := by
  have h := MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum (convex_Icc (0 : ℝ) 2)
    (Finset.Icc 1 n) fun k _ => (convexOn_pow k).subset Icc_subset_Ici_self (convex_Icc 0 2)
  exact (convexOn_const 1 (convex_Icc 0 2)).add (h.smul (by norm_num))

variable {n : ℕ} {x : ℝ} {ψ : ℝ → ℝ}

-- The linear term alone contributes `1 / 2` to the derivative.
private theorem half_le_curveDeriv (hn : 1 ≤ n) (hx : 0 ≤ x) : 1 / 2 ≤ curveDeriv n x := by
  have h := Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) * x ^ (k - 1))
    (fun k _ => by positivity) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one] at h
  simp only [curveDeriv]
  linarith

private theorem curveDeriv_pos (hn : 1 ≤ n) (hx : 0 ≤ x) : 0 < curveDeriv n x :=
  one_half_pos.trans_le (half_le_curveDeriv hn hx)

private theorem strictMonoOn_curve (hn : 1 ≤ n) : StrictMonoOn (curve n) (Icc 0 2) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 2)
    (contDiff_curve n 0).continuous.continuousOn
    (fun x _ => (hasDerivAt_curve n x).hasDerivWithinAt)
    fun _ hx => curveDeriv_pos hn (interior_subset hx).1

private theorem bijOn_curve (hn : 1 ≤ n) : BijOn (curve n) (Icc 0 2) (Icc 1 (2 ^ n)) := by
  have hmaps := (strictMonoOn_curve hn).monotoneOn.mapsTo_Icc
  have hsurj := intermediate_value_Icc (zero_le_two (α := ℝ))
    (contDiff_curve n 0).continuous.continuousOn
  rw [curve_zero, curve_two] at hmaps hsurj
  exact ⟨hmaps, (strictMonoOn_curve hn).injOn, hsurj⟩

private theorem bijOn_inverse (hn : 1 ≤ n)
    (hψ : InvOn ψ (curve n) (Icc 0 2) (Icc 1 (2 ^ n))) : BijOn ψ (Icc 1 (2 ^ n)) (Icc 0 2) :=
  (bijOn_curve hn).symm hψ.symm

private theorem contDiffOn_inverse (hn : 1 ≤ n)
    (hψ : InvOn ψ (curve n) (Icc 0 2) (Icc 1 (2 ^ n))) : ContDiffOn ℝ 1 ψ (Icc 1 (2 ^ n)) :=
  Real.contDiffOn_inverse_interval
    ⟨0, left_mem_Icc.2 zero_le_two, 2, right_mem_Icc.2 zero_le_two, two_ne_zero.symm⟩
    (.inl (strictMonoOn_curve hn)) (bijOn_curve hn).mapsTo (bijOn_inverse hn hψ).mapsTo hψ
    (contDiff_curve n 1).contDiffOn fun x hx => by
      rw [(hasDerivAt_curve n x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc two_pos x hx)]
      exact (curveDeriv_pos hn hx.1).ne'

private theorem hasDerivAt_inverse (hn : 1 ≤ n)
    (hψ : InvOn ψ (curve n) (Icc 0 2) (Icc 1 (2 ^ n))) (hx : x ∈ Ioo 0 2) :
    HasDerivAt ψ (1 / curveDeriv n x) (curve n x) := by
  have hx' := Ioo_subset_Icc_self hx
  have h0 := strictMonoOn_curve hn (left_mem_Icc.2 zero_le_two) hx' hx.1
  have h2 := strictMonoOn_curve hn hx' (right_mem_Icc.2 zero_le_two) hx.2
  rw [curve_zero] at h0
  rw [curve_two] at h2
  rw [one_div]
  exact (Real.hasDerivWithinAt_inverse_interval hx' (.inl (strictMonoOn_curve hn))
    (bijOn_curve hn).mapsTo (bijOn_inverse hn hψ).mapsTo hψ
    (hasDerivAt_curve n x).hasDerivWithinAt (curveDeriv_pos hn hx.1.le).ne').hasDerivAt
      (Icc_mem_nhds h0 h2)

end Curve

/-! ### The main theorem -/

/-- **Mean total cell count in the antibiotic-killing branching model.** Take the two-type
Galton–Watson model of antibiotic killing on a probability space: the offspring pairs, one for each
generation `n` and each index `i`, are independent and equal to `(0, 1)`, `(1, 0)` and `(2, 0)`
(death, survival without division, division) with probabilities `p₀, p₁, p₂ ≥ 0` of sum `1`, and
dead cells accumulate. Let `m = p₁ + 2 p₂` be the offspring mean. Let `Xₙ` and `Yₙ` be the live and
dead counts after `n` generations from one live cell, let `Zₙ(x₀)` be the total count after `n`
generations from `x₀ ≥ 1` live cells, for the same offspring pairs, and let `μₙ = 𝔼 Zₙ(1)`. Power
sums use `0 ^ 0 = 1`, and an empty sum is `0`.

1. *Exact expectations.* For every `n ≥ 0`, the counts `Xₙ`, `Yₙ` and `Zₙ(x₀)` are integrable, with
   `𝔼 Xₙ = m ^ n`, `𝔼 Yₙ = p₀ ∑_{k < n} m ^ k` and `𝔼 Zₙ(x₀) = x₀ μₙ` for every `x₀ ≥ 1`. Moreover
   `μₙ = m ^ n + p₀ ∑_{k < n} m ^ k`, which is `(p₂ m ^ n - p₀) / (m - 1)` if `m ≠ 1` and
   `1 + p₀ n` if `m = 1`.
2. *Sharp bounds at fixed offspring mean.* For every `n ≥ 0`:
   `m ^ n ≤ μₙ ≤ 1 + m (m ^ n - 1) / (2 (m - 1))` if `m > 1`; `1 ≤ μₙ ≤ 1 + n / 2` if `m = 1`; and
   `1 ≤ μₙ ≤ 1 + m (1 - m ^ n) / (2 (1 - m))` if `m < 1`. For every `r ∈ [0, 2]` there are models
   with offspring mean `m = r` that attain these bounds for every `n ≥ 0`. A model with
   `(p₀, p₁, p₂) = (1 - r / 2, 0, r / 2)` attains the upper bound. The lower bound is attained by a
   model with `(p₀, p₁, p₂) = (0, 2 - r, r - 1)` when `r ≥ 1`, and by a model with
   `(p₀, p₁, p₂) = (1 - r, r, 0)` when `r ≤ 1`. By part 1, `μₙ` depends only on `n` and the
   probabilities, so every model with these probabilities attains the bound.
3. *Monotonicity and inverse when `p₁ = 0`.* If `p₁ = 0`, then `p₂ = m / 2`, `p₀ = 1 - m / 2` and
   `μₙ = νₙ(m)` for every `n ≥ 0`, where `νₙ(x) = 1 + (1 / 2) ∑_{k = 1}^n x ^ k`. This polynomial
   is `1 + x (x ^ n - 1) / (2 (x - 1))` at every `x ≠ 1` in `[0, 2]`, and `1 + n / 2` at `x = 1`.
   For every `n ≥ 1`, `νₙ` maps `[0, 2]` bijectively onto `[1, 2 ^ n]`, and on `[0, 2]` it is
   strictly increasing, convex and smooth, with derivative
   `νₙ'(x) = (1 / 2) ∑_{k = 1}^n k x ^ (k - 1) ≥ 1 / 2`. Every function `ψ : ℝ → ℝ` that is
   inverse to `νₙ` between these two intervals maps `[1, 2 ^ n]` bijectively onto `[0, 2]`, is
   continuous and strictly increasing on `[1, 2 ^ n]`, and is continuously differentiable on
   `(1, 2 ^ n)`, with derivative `1 / νₙ'(x)` at `νₙ(x)` for every `x ∈ (0, 2)`.

The concentration `c ≥ 0` and the Hill parameters `α, β > 0` belong to the model; none of these
statements depends on them.

Source: [A. Bogdanov, P. Kevei, M. Szalai and D. Virok, *Stochastic Modeling of In Vitro
Bactericidal Potency* (Section 2, Lemma 1 and Eqs. (4)–(6); Section 3; numbering of the authors'
manuscript arXiv:2104.11525v1)][bogdanov2022potency]. -/
theorem mean_total_cell_count
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (c p₀ p₁ p₂ : ℝ) (hc : 0 ≤ c)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1)
    (offspring : ℕ → ℕ → Ω → ℕ × ℕ)
    (hlaw : ∀ n i, HasLaw (offspring n i)
      (ENNReal.ofReal p₀ • Measure.dirac (0, 1) +
        ENNReal.ofReal p₁ • Measure.dirac (1, 0) +
        ENNReal.ofReal p₂ • Measure.dirac (2, 0)) P)
    (hind : iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    let model (x₀ : ℕ) (hx₀ : 1 ≤ x₀) :=
      two_type_galton_watson_antibiotic_model P c p₀ p₁ p₂ hc hp₀ hp₁ hp₂ hsum
        offspring hlaw hind x₀ hx₀ α β hα hβ
    let m : ℝ := (model 1 le_rfl).offspringMean
    let X (n : ℕ) (ω : Ω) : ℝ := ((model 1 le_rfl).population n ω).1
    let Y (n : ℕ) (ω : Ω) : ℝ := ((model 1 le_rfl).population n ω).2
    let Z (x₀ : ℕ) (hx₀ : 1 ≤ x₀) (n : ℕ) (ω : Ω) : ℝ := (model x₀ hx₀).totalCount n ω
    let μ (n : ℕ) : ℝ := ∫ ω, Z 1 le_rfl n ω ∂P
    let ν (n : ℕ) (x : ℝ) : ℝ := 1 + 1 / 2 * ∑ k ∈ Finset.Icc 1 n, x ^ k
    let ν' (n : ℕ) (x : ℝ) : ℝ := 1 / 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * x ^ (k - 1)
    -- Some model with probabilities `q₀`, `q₁` and `q₂` has expected total count `a n` after `n`
    -- generations from one live cell, for every `n`.
    let attained (q₀ q₁ q₂ : ℝ) (a : ℕ → ℝ) : Prop :=
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (offspring' : ℕ → ℕ → Ω' → ℕ × ℕ)
        (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq : q₀ + q₁ + q₂ = 1)
        (hlaw' : ∀ n i, HasLaw (offspring' n i)
          (ENNReal.ofReal q₀ • Measure.dirac (0, 1) +
            ENNReal.ofReal q₁ • Measure.dirac (1, 0) +
            ENNReal.ofReal q₂ • Measure.dirac (2, 0)) P')
        (hind' : iIndepFun (fun j : ℕ × ℕ => offspring' j.1 j.2) P'),
        ∀ n, ∫ ω, ((two_type_galton_watson_antibiotic_model P' c q₀ q₁ q₂ hc hq₀ hq₁ hq₂ hq
          offspring' hlaw' hind' 1 le_rfl α β hα hβ).totalCount n ω : ℝ) ∂P' = a n
    -- 1. Exact expectations.
    (∀ n,
      (Integrable (X n) P ∧ ∫ ω, X n ω ∂P = m ^ n) ∧
      (Integrable (Y n) P ∧ ∫ ω, Y n ω ∂P = p₀ * ∑ k ∈ Finset.range n, m ^ k) ∧
      (∀ x₀ (hx₀ : 1 ≤ x₀), Integrable (Z x₀ hx₀ n) P ∧ ∫ ω, Z x₀ hx₀ n ω ∂P = x₀ * μ n) ∧
      μ n = m ^ n + p₀ * ∑ k ∈ Finset.range n, m ^ k ∧
      (m ≠ 1 → μ n = (p₂ * m ^ n - p₀) / (m - 1)) ∧
      (m = 1 → μ n = 1 + p₀ * n)) ∧
    -- 2. Sharp bounds at fixed offspring mean.
    (∀ n,
      (1 < m → m ^ n ≤ μ n ∧ μ n ≤ 1 + m * (m ^ n - 1) / (2 * (m - 1))) ∧
      (m = 1 → 1 ≤ μ n ∧ μ n ≤ 1 + n / 2) ∧
      (m < 1 → 1 ≤ μ n ∧ μ n ≤ 1 + m * (1 - m ^ n) / (2 * (1 - m)))) ∧
    (∀ r ∈ Icc (0 : ℝ) 2,
      (1 < r → attained (1 - r / 2) 0 (r / 2) fun n => 1 + r * (r ^ n - 1) / (2 * (r - 1))) ∧
      (r = 1 → attained (1 - r / 2) 0 (r / 2) fun n => 1 + n / 2) ∧
      (r < 1 → attained (1 - r / 2) 0 (r / 2) fun n => 1 + r * (1 - r ^ n) / (2 * (1 - r))) ∧
      (1 ≤ r → attained 0 (2 - r) (r - 1) fun n => r ^ n) ∧
      (r ≤ 1 → attained (1 - r) r 0 fun _ => 1)) ∧
    -- 3. Monotonicity and inverse when `p₁ = 0`.
    (p₁ = 0 → p₂ = m / 2 ∧ p₀ = 1 - m / 2 ∧ ∀ n, μ n = ν n m) ∧
    (∀ n, ∀ x ∈ Icc (0 : ℝ) 2, (x ≠ 1 → ν n x = 1 + x * (x ^ n - 1) / (2 * (x - 1))) ∧
      (x = 1 → ν n x = 1 + n / 2)) ∧
    (∀ n, 1 ≤ n →
      BijOn (ν n) (Icc 0 2) (Icc 1 (2 ^ n)) ∧
      StrictMonoOn (ν n) (Icc 0 2) ∧
      ConvexOn ℝ (Icc 0 2) (ν n) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (ν n) (Icc 0 2) ∧
      (∀ x ∈ Icc (0 : ℝ) 2, HasDerivAt (ν n) (ν' n x) x ∧ 1 / 2 ≤ ν' n x) ∧
      ∀ ψ : ℝ → ℝ, InvOn ψ (ν n) (Icc 0 2) (Icc 1 (2 ^ n)) →
        BijOn ψ (Icc 1 (2 ^ n)) (Icc 0 2) ∧
        ContinuousOn ψ (Icc 1 (2 ^ n)) ∧
        StrictMonoOn ψ (Icc 1 (2 ^ n)) ∧
        ContDiffOn ℝ 1 ψ (Ioo 1 (2 ^ n)) ∧
        ∀ x ∈ Ioo (0 : ℝ) 2, HasDerivAt ψ (1 / ν' n x) (ν n x)) := by
  intro model m X Y Z μ ν ν' attained
  have hm : m = p₁ + 2 * p₂ := (model 1 le_rfl).mean_eq
  have hs (n : ℕ) : 0 ≤ ∑ k ∈ Finset.range n, m ^ k :=
    Finset.sum_nonneg fun k _ => pow_nonneg (by rw [hm]; positivity) k
  have hgeom (n : ℕ) := geom_sum_mul m n
  have hμ (n : ℕ) : μ n = m ^ n + p₀ * ∑ k ∈ Finset.range n, m ^ k := by
    simpa using (total_moments (model 1 le_rfl) hlaw hind n).2
  -- Since `m - 1 + p₀ = p₂`, the mean is also `1 + p₂ (1 + m + ⋯ + m ^ (n - 1))`.
  have hμ₂ (n : ℕ) : μ n = 1 + p₂ * ∑ k ∈ Finset.range n, m ^ k := by
    rw [hμ]
    linear_combination -hgeom n + (∑ k ∈ Finset.range n, m ^ k) * (hm + hsum)
  have hν (n : ℕ) : ν n m = 1 + m / 2 * ∑ k ∈ Finset.range n, m ^ k := curve_eq n m
  -- The lower and the upper bound, for every offspring mean.
  have hpow (n : ℕ) : m ^ n ≤ μ n := by
    rw [hμ]
    linarith [mul_nonneg hp₀ (hs n)]
  have hone (n : ℕ) : 1 ≤ μ n := by
    rw [hμ₂]
    linarith [mul_nonneg hp₂ (hs n)]
  have hle (n : ℕ) : μ n ≤ ν n m := by
    rw [hμ₂, hν]
    linarith [mul_le_mul_of_nonneg_right (show p₂ ≤ m / 2 by linarith) (hs n)]
  have heq (h : p₂ = m / 2) (n : ℕ) : μ n = ν n m := by rw [hμ₂, hν, ← h]
  have hhalf (h : p₁ = 0) : p₂ = m / 2 := by linarith
  -- Every probability vector has a model, and `total_moments` gives its expected total count.
  have hattained {q₀ q₁ q₂ r : ℝ} {a : ℕ → ℝ} (hq₀ : 0 ≤ q₀) (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
      (hq : q₀ + q₁ + q₂ = 1) (hr : q₁ + 2 * q₂ = r)
      (ha : ∀ n, r ^ n + q₀ * ∑ k ∈ Finset.range n, r ^ k = a n) : attained q₀ q₁ q₂ a := by
    obtain ⟨Ω', _, P', _, offspring', hlaw', hind'⟩ := exists_offspring hq₀ hq₁ hq₂ hq
    refine ⟨Ω', _, P', ‹_›, offspring', hq₀, hq₁, hq₂, hq, hlaw', hind', fun n => ?_⟩
    have h := (total_moments (two_type_galton_watson_antibiotic_model P' c q₀ q₁ q₂ hc hq₀ hq₁ hq₂
      hq offspring' hlaw' hind' 1 le_rfl α β hα hβ) hlaw' hind' n).2
    rwa [ModelData.mean_eq, hr, ha, Nat.cast_one, one_mul] at h
  refine ⟨fun n => ⟨?_, ?_, fun x₀ hx₀ => ?_, hμ n, fun h => ?_, fun h => ?_⟩, fun n => ?_,
    fun r hr => ?_, fun h => ⟨hhalf h, ?_, heq (hhalf h)⟩,
    fun n x _ => ⟨curve_of_ne_one n, fun h => h ▸ curve_one n⟩, fun n hn => ?_⟩
  · obtain ⟨h, h'⟩ := live_moments (model 1 le_rfl) hlaw hind n
    exact ⟨h.integrable one_le_two, by simpa using h'⟩
  · obtain ⟨h, h'⟩ := dead_moments (model 1 le_rfl) hlaw hind n
    exact ⟨h.integrable one_le_two, by simpa using h'⟩
  · obtain ⟨h, h'⟩ := total_moments (model x₀ hx₀) hlaw hind n
    exact ⟨h, h'.trans (by rw [hμ]; rfl)⟩
  · rw [eq_div_iff (sub_ne_zero.2 h), hμ₂]
    linear_combination p₂ * hgeom n + hm + hsum
  · simp [hμ, h]
  · obtain ⟨hgt, hat, hlt⟩ := curve_closed n m
    exact ⟨fun h => ⟨hpow n, (hle n).trans_eq (hgt h)⟩,
      fun h => ⟨hone n, (hle n).trans_eq (hat h)⟩, fun h => ⟨hone n, (hle n).trans_eq (hlt h)⟩⟩
  · have hup {a : ℕ → ℝ} (h : ∀ n, curve n r = a n) : attained (1 - r / 2) 0 (r / 2) a :=
      hattained (by linarith [hr.2]) le_rfl (by linarith [hr.1]) (by ring) (by ring) fun n => by
        rw [← h, curve_eq]
        linear_combination -geom_sum_mul r n
    exact ⟨fun h => hup fun n => (curve_closed n r).1 h,
      fun h => hup fun n => (curve_closed n r).2.1 h,
      fun h => hup fun n => (curve_closed n r).2.2 h,
      fun h => hattained le_rfl (by linarith [hr.2]) (by linarith) (by ring) (by ring)
        fun n => by ring,
      fun h => hattained (by linarith) hr.1 le_rfl (by ring) (by ring)
        fun n => by linear_combination -geom_sum_mul r n⟩
  · linarith [hhalf h]
  · exact ⟨bijOn_curve hn, strictMonoOn_curve hn, convexOn_curve n,
      (contDiff_curve n _).contDiffOn,
      fun x hx => ⟨hasDerivAt_curve n x, half_le_curveDeriv hn hx.1⟩,
      fun ψ hψ => ⟨bijOn_inverse hn hψ, (contDiffOn_inverse hn hψ).continuousOn,
        Function.strictMonoOn_of_rightInvOn_of_mapsTo (strictMonoOn_curve hn) hψ.2
          (bijOn_inverse hn hψ).mapsTo,
        (contDiffOn_inverse hn hψ).mono Ioo_subset_Icc_self,
        fun x hx => hasDerivAt_inverse hn hψ hx⟩⟩

end Domains.Biology.Biophysics.TwoTypeGaltonWatsonAntibiotic
