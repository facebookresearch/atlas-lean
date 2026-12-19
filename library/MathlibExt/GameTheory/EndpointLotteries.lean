/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Convex.Function
public import MathlibExt.GameTheory.CompactMixedMinimax
import Mathlib.Topology.Sion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # Endpoint lotteries for convex interval games -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace MathlibExt.GameTheory.EndpointLotteries

open MathlibExt.GameTheory.CompactMixedMinimax

private theorem int_cont {μ : Measure I} [IsFiniteMeasure μ] {f : I → ℝ} (hc : Continuous f) :
    Integrable f μ := hc.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **An endpoint lottery against a pure action for separately convex payoffs.**
Both players choose a point of the real unit interval. The row player maximizes the expected
real payoff $A(x,y)$ and the column player minimizes it; their randomizations are independent
Borel probability laws. Suppose $A$ is continuous on the unit square and convex in each input
there when the other is fixed. Values of the representing function outside the square do not
matter. There are $p,y\in[0,1]$ such that the row lottery putting mass $p$ at $1$ and $1-p$
at $0$, paired with the pure column $y$, is a saddle. Its payoff bounds every competing row
law from above against $y$, and every competing column law from below against this lottery.
Either endpoint may receive zero mass.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.24, p. 54, second part, asks for an optimal row law using two points and a pure
optimal column. The endpoint specialization and the displayed integral bounds are derived here. -/
theorem exists_endpoint_pure_saddle (A : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (Function.uncurry A) ((Icc (0 : ℝ) 1) ×ˢ Icc 0 1))
    (hx : ∀ y ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x => A x y))
    (hy : ∀ x ∈ Icc (0 : ℝ) 1, ConvexOn ℝ (Icc (0 : ℝ) 1) (A x)) :
    ∃ p y : I, ∀ μ ν : ProbabilityMeasure I,
      (∫ x : I, A x y ∂(μ : Measure I)) ≤ ∫ x : I, A x y ∂(bernoulliMeasure 1 0 p) ∧
      (∫ x : I, A x y ∂(bernoulliMeasure 1 0 p)) ≤
        ∫ x : I, ∫ z : I, A x z ∂(ν : Measure I) ∂(bernoulliMeasure 1 0 p) := by
  let J := Icc (0 : ℝ) 1
  have h0 : (0 : ℝ) ∈ J := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ J := ⟨zero_le_one, le_rfl⟩
  have rowC {x : ℝ} (h : x ∈ J) : ContinuousOn (A x) J :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨h, ht⟩)
  have colC {y : ℝ} (h : y ∈ J) : ContinuousOn (fun x => A x y) J :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, h⟩)
  let f y p := p * A 1 y + (1-p) * A 0 y
  have fy p : ContinuousOn (fun y => f y p) J :=
    (continuousOn_const.mul (rowC h1)).add (continuousOn_const.mul (rowC h0))
  have cv p (hp : p ∈ J) : ConvexOn ℝ J (fun y => f y p) :=
    ((hy 1 h1).smul hp.1).add ((hy 0 h0).smul (sub_nonneg.mpr hp.2))
  have cc y : ConcaveOn ℝ J (f y) := by
    refine ⟨convex_Icc .., ?_⟩
    intro a _ b _ r s _ _ hrs
    simp only [f, smul_eq_mul]
    apply le_of_eq; linear_combination (A 0 y) * hrs
  obtain ⟨y, yJ, p, pJ, saddle⟩ := Sion.exists_isSaddlePointOn (X := J) (Y := J) (f := f)
    ⟨0, h0⟩ (convex_Icc ..) isCompact_Icc (fun p _ => (fy p).lowerSemicontinuousOn)
    (fun p h => (cv p h).quasiconvexOn) (convex_Icc ..) ⟨0, h0⟩ isCompact_Icc
    (fun y _ => (show Continuous (f y) by dsimp [f]; fun_prop).continuousOn.upperSemicontinuousOn)
    (fun y _ => (cc y).quasiconcaveOn)
  refine ⟨⟨p, pJ⟩, ⟨y, yJ⟩, fun μ ν => ?_⟩
  simp only [integral_bernoulliMeasure, smul_eq_mul, Set.Icc.coe_one, Set.Icc.coe_zero]
  constructor
  · have bound (x : I) : A x y ≤ f y p := by
      have chord := (hx y yJ).2 h1 h0 x.2.1 (sub_nonneg.mpr x.2.2)
        (show (x : ℝ) + (1-x) = 1 by ring)
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero] at chord
      exact chord.trans (saddle y yJ x x.2)
    exact (integral_mono (int_cont (continuousOn_iff_continuous_domRestrict.mp (colC yJ)))
      (integrable_const (f y p)) bound).trans_eq (by simp [f])
  · have hI₁ : Integrable (fun z : I => A 1 z) (ν : Measure I) :=
      int_cont (continuousOn_iff_continuous_domRestrict.mp (rowC h1))
    have hI₀ : Integrable (fun z : I => A 0 z) (ν : Measure I) :=
      int_cont (continuousOn_iff_continuous_domRestrict.mp (rowC h0))
    have le := integral_mono (μ := (ν : Measure I)) (integrable_const (f y p))
      ((hI₁.const_mul p).add (hI₀.const_mul (1-p))) (fun z => saddle z z.2 p pJ)
    simpa only [integral_const, probReal_univ, one_smul, Pi.add_apply, integral_add
      (hI₁.const_mul p) (hI₀.const_mul (1-p)), integral_const_mul] using le

/-- **The absolute-distance gain on the unit square.**
The continuous function on $[0,1]^2$ sending $(x,y)$ to $|x-y|$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.24, p. 54, specifies the distance payoff. -/
-- With `CompactMixedMinimax.expectedGain` it gives the expected payoff of the distance game.
def distanceGain : C(I × I, ℝ) := ⟨fun z => |(z.1 : ℝ) - z.2|, by fun_prop⟩

-- `expectedGain` integrates over the row law inside; Fubini gives the other order.
private theorem expectedGain_distance (μ ν : ProbabilityMeasure I) :
    expectedGain distanceGain μ ν =
      ∫ x : I, ∫ y : I, |(x : ℝ) - y| ∂(ν : Measure I) ∂(μ : Measure I) := by
  have hc : Continuous (fun z : I × I => |(z.1 : ℝ) - z.2|) := by fun_prop
  have hf : Integrable (fun z : I × I => |(z.1 : ℝ) - z.2|) ((μ : Measure I).prod ν) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [eq_comm]
  exact integral_integral_swap hf

private noncomputable def half : I := ⟨1/2, by constructor <;> norm_num⟩
private noncomputable abbrev pure (y : I) : ProbabilityMeasure I := ⟨Measure.dirac y, inferInstance⟩
private noncomputable abbrev ends (p : I) : ProbabilityMeasure I :=
  ⟨bernoulliMeasure (1 : I) 0 p, inferInstance⟩

private theorem pure_col (μ : ProbabilityMeasure I) (y : I) :
    expectedGain distanceGain μ (pure y) = ∫ x : I, |(x : ℝ) - y| ∂(μ : Measure I) := by
  rw [expectedGain_distance]
  change (∫ x : I, ∫ z : I, |(x : ℝ) - z| ∂Measure.dirac y ∂(μ : Measure I)) = _
  simp only [integral_dirac]

private theorem pure_row (ν : ProbabilityMeasure I) (x : I) :
    expectedGain distanceGain (pure x) ν = ∫ y : I, |(x : ℝ) - y| ∂(ν : Measure I) := by
  rw [expectedGain_distance]
  exact integral_dirac _ _

private theorem integral_one_sub (ν : ProbabilityMeasure I) :
    (∫ y : I, 1 - (y : ℝ) ∂(ν : Measure I)) = 1 - ∫ y : I, (y : ℝ) ∂(ν : Measure I) := by
  rw [integral_sub (integrable_const _) (int_cont continuous_subtype_val)]; simp

private theorem equalizes (ν : ProbabilityMeasure I) :
    expectedGain distanceGain (ends half) ν = 1/2 := by
  rw [expectedGain_distance]
  change (∫ x : I, _ ∂(bernoulliMeasure (1 : I) 0 half)) = _
  rw [integral_bernoulliMeasure]
  have a (y : I) : |1 - (y : ℝ)| = 1 - y := abs_of_nonneg (sub_nonneg.mpr y.2.2)
  have b (y : I) : |(y : ℝ)| = y := abs_of_nonneg y.2.1
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, zero_sub, abs_neg, a, b, smul_eq_mul, half]
  rw [integral_one_sub]; ring

private theorem midpoint_upper (μ : ProbabilityMeasure I) :
    expectedGain distanceGain μ (pure half) ≤ 1/2 := by
  rw [pure_col]
  calc _ ≤ ∫ _ : I, (1/2 : ℝ) ∂(μ : Measure I) :=
          integral_mono (int_cont (continuous_subtype_val.sub continuous_const).abs)
            (integrable_const _) (fun x => abs_le.mpr ⟨by dsimp [half]; linarith [x.2.1],
              by dsimp [half]; linarith [x.2.2]⟩)
       _ = _ := by simp

private theorem at_zero (μ : ProbabilityMeasure I) :
    expectedGain distanceGain μ (pure 0) = ∫ x : I, (x : ℝ) ∂(μ : Measure I) := by
  rw [pure_col]; simp only [Set.Icc.coe_zero, sub_zero, fun (x : I) => abs_of_nonneg x.2.1]

private theorem at_one (μ : ProbabilityMeasure I) :
    expectedGain distanceGain μ (pure 1) = 1 - ∫ x : I, (x : ℝ) ∂(μ : Measure I) := by
  rw [pure_col, ← integral_one_sub]
  apply integral_congr_ae; filter_upwards with x
  simp only [Set.Icc.coe_one, abs_of_nonpos (sub_nonpos.mpr x.2.2), neg_sub]

private theorem swap (μ ν : ProbabilityMeasure I) :
    expectedGain distanceGain μ ν = expectedGain distanceGain ν μ := by
  rw [expectedGain_distance]
  unfold expectedGain
  congr 1
  funext x
  congr 1
  funext y
  exact abs_sub_comm _ _

private theorem nonneg (μ ν : ProbabilityMeasure I) : 0 ≤ expectedGain distanceGain μ ν := by
  rw [expectedGain_distance]
  exact integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _

private theorem bounded (μ ν : ProbabilityMeasure I) : expectedGain distanceGain μ ν ≤ 1 := by
  rw [expectedGain_distance]
  have inner (x : I) : (∫ y : I, |(x : ℝ) - y| ∂(ν : Measure I)) ≤ 1 := by
    have hi := int_cont (μ := (ν : Measure I))
      ((continuous_const (y := (x : ℝ))).sub continuous_subtype_val).abs
    have h (y : I) : |(x : ℝ) - y| ≤ 1 := abs_le.mpr
      ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
    exact (integral_mono hi (integrable_const _) h).trans_eq (by simp)
  have hc : Continuous (fun z : I × I => |(z.1 : ℝ) - z.2|) := by fun_prop
  have hf : Integrable (fun z : I × I => |(z.1 : ℝ) - z.2|) ((μ : Measure I).prod ν) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (integral_mono hf.integral_prod_left (integrable_const _) inner).trans_eq (by simp)

/-- **Value one half for the absolute-distance game.**
Two players choose independently from the real unit interval according to Borel probability
laws. The first maximizes the expected absolute difference, `expectedGain distanceGain`, and
the second minimizes it. Giving both endpoints equal mass yields exactly $1/2$ against every
column law; choosing the midpoint with certainty limits every row law to at most $1/2$. These
strategies therefore attain the zero-sum value $1/2$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.24, p. 54, first part, asks for the value. The two strategy witnesses and the
row equalization identity for every Borel opponent are proved here. -/
theorem distance_value_half :
    let h : I := ⟨1 / 2, by constructor <;> norm_num⟩
    (⨆ μ, ⨅ ν, expectedGain distanceGain μ ν) = 1 / 2 ∧
    (⨅ ν, ⨆ μ, expectedGain distanceGain μ ν) = 1 / 2 ∧
    (∀ ν, expectedGain distanceGain ⟨bernoulliMeasure 1 0 h, inferInstance⟩ ν = 1 / 2) ∧
    ∀ μ, expectedGain distanceGain μ ⟨Measure.dirac h, inferInstance⟩ ≤ 1 / 2 := by
  let : Nonempty (ProbabilityMeasure I) := ⟨pure half⟩
  have lo μ : BddBelow (Set.range (expectedGain distanceGain μ)) :=
    ⟨0, Set.forall_mem_range.mpr (nonneg μ)⟩
  have hi ν : BddAbove (Set.range (fun μ => expectedGain distanceGain μ ν)) :=
    ⟨1, Set.forall_mem_range.mpr (fun μ => bounded μ ν)⟩
  have row μ : (⨅ ν, expectedGain distanceGain μ ν) ≤ 1/2 :=
    (ciInf_le (lo μ) (pure half)).trans (midpoint_upper μ)
  have col ν : 1/2 ≤ ⨆ μ, expectedGain distanceGain μ ν :=
    (equalizes ν).symm.le.trans (le_ciSup (hi ν) (ends half))
  refine ⟨le_antisymm (ciSup_le row) ?_, le_antisymm ?_ (le_ciInf col), equalizes, midpoint_upper⟩
  · have witness := le_ciSup (f := fun μ => ⨅ ν, expectedGain distanceGain μ ν)
      ⟨1/2, Set.forall_mem_range.mpr row⟩ (ends half)
    simpa only [equalizes, ciInf_const] using witness
  · have witness := ciInf_le (f := fun ν => ⨆ μ, expectedGain distanceGain μ ν)
      ⟨1/2, Set.forall_mem_range.mpr col⟩ (pure half)
    exact witness.trans (ciSup_le midpoint_upper)

/-- **All optimal row lotteries in the absolute-distance game.**
Let $\mu$ be a Borel probability law on $[0,1]$ used by the maximizing player; the minimizing
player independently chooses any Borel probability law on the same interval. The expected
payoff of $|x-y|$, `expectedGain distanceGain μ ν`, is at least $1/2$ against every opponent
law $\nu$ if and only if $\mu$ is the fair lottery on the two endpoints. Thus the maximizing
law at the game value is unique.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.24, p. 54, asks for the distance game's value. This characterization of every
optimal maximizing law, including uniqueness, is derived here. -/
theorem distance_row_optimal_iff (μ : ProbabilityMeasure I) :
    (∀ ν, 1 / 2 ≤ expectedGain distanceGain μ ν) ↔
      (μ : Measure I) = bernoulliMeasure 1 0 ⟨1 / 2, by constructor <;> norm_num⟩ := by
  constructor
  · intro opt
    have lower := opt (pure 0); rw [at_zero] at lower
    have upper := opt (pure 1); rw [at_one] at upper
    have mean : ∫ x : I, (x : ℝ) ∂(μ : Measure I) = 1/2 := by linarith
    have mid := (midpoint_upper μ).antisymm (opt (pure half))
    rw [pure_col] at mid
    have bound (x : I) : |(x : ℝ) - half| ≤ 1/2 := abs_le.mpr
      ⟨by dsimp [half]; linarith [x.2.1], by dsimp [half]; linarith [x.2.2]⟩
    have tight := (integral_eq_iff_of_ae_le (μ := (μ : Measure I))
      (int_cont (continuous_subtype_val.sub (continuous_const (y := (half : ℝ)))).abs)
      (integrable_const (1/2 : ℝ)) (ae_of_all _ bound)).mp (by simpa using mid)
    have endpoints : ∀ᵐ x ∂(μ : Measure I), x = (0 : I) ∨ x = (1 : I) := by
      filter_upwards [tight] with x hx
      change |(x : ℝ) - 1/2| = 1/2 at hx
      rcases le_total (x : ℝ) (1/2) with h | h
      · left; apply Subtype.ext; change (x : ℝ) = 0; rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx
        linarith
      · right; apply Subtype.ext; change (x : ℝ) = 1; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx
        linarith
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_bernoulliMeasure]
    have affine : (fun x : I => f x) =ᵐ[(μ : Measure I)]
        (fun x => f 0 + (x : ℝ) * (f 1 - f 0)) := by
      filter_upwards [endpoints] with x hx
      rcases hx with rfl | rfl <;> simp
    rw [integral_congr_ae affine, integral_add (integrable_const _)
      ((int_cont continuous_subtype_val).mul_const _), integral_mul_const, mean]
    simp only [integral_const, probReal_univ, smul_eq_mul]; ring
  · intro eq ν
    have e : μ = ends half := Subtype.ext eq
    rw [e, equalizes]

/-- **All optimal column lotteries in the absolute-distance game.**
A minimizing Borel probability law $\nu$ on the real unit interval keeps the expected absolute
difference, `expectedGain distanceGain μ ν`, at most $1/2$ against every independently
randomized maximizing law $\mu$ on that interval if and only if its mean is $1/2$. In
particular a pure midpoint is optimal, but the minimizing player need not use a pure strategy.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 2.24, p. 54, first part, specifies the game and asks for its value. The mean criterion
for the entire set of minimizing strategies is derived here. -/
theorem distance_column_optimal_iff (ν : ProbabilityMeasure I) :
    (∀ μ, expectedGain distanceGain μ ν ≤ 1 / 2) ↔
      (∫ y : I, (y : ℝ) ∂(ν : Measure I)) = 1 / 2 := by
  constructor
  · intro opt
    have u := opt (pure 0); rw [swap, at_zero] at u
    have l := opt (pure 1); rw [swap, at_one] at l
    linarith
  · intro mean μ
    have hi : Integrable (fun y : I => (y : ℝ)) (ν : Measure I) := int_cont continuous_subtype_val
    have inner (x : I) : (∫ y : I, |(x : ℝ) - y| ∂(ν : Measure I)) ≤ 1/2 := by
      have bound (y : I) : |(x : ℝ) - y| ≤ (1-x) * y + x * (1-y) := by
        apply abs_le.mpr
        constructor
        · nlinarith [mul_nonneg x.2.1 (sub_nonneg.mpr y.2.2)]
        · nlinarith [mul_nonneg y.2.1 (sub_nonneg.mpr x.2.2)]
      have le := integral_mono (μ := (ν : Measure I)) (int_cont (continuous_const.sub
        continuous_subtype_val).abs) ((hi.const_mul (1-(x : ℝ))).add (((integrable_const 1).sub
        hi).const_mul (x : ℝ))) bound
      simp only [Pi.add_apply, Pi.sub_apply] at le
      have hr : Integrable (fun y : I => 1 - (y : ℝ)) (ν : Measure I) := (integrable_const 1).sub hi
      rw [integral_add (hi.const_mul _) (hr.const_mul _),
        integral_const_mul, integral_const_mul, integral_one_sub, mean] at le
      linarith
    have hc : Continuous (fun z : I × I => |(z.1 : ℝ) - z.2|) := by fun_prop
    have hf : Integrable (fun z : I × I => |(z.1 : ℝ) - z.2|) ((μ : Measure I).prod ν) :=
      hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [expectedGain_distance]
    exact (integral_mono hf.integral_prod_left (integrable_const (1/2 : ℝ)) inner).trans_eq
      (by simp)

end MathlibExt.GameTheory.EndpointLotteries
