/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SpinGlass.GuerraBound
public import Mathlib.Topology.Order.Real
import MathlibExt.Probability.Statistics.SteinLemma
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# The Parisi formula for the SK model

Talagrand's Theorem 1.1 computes the limiting free energy of mean-field Gaussian spin glasses. This
file proves it for the Sherrington–Kirkpatrick model with `β > 0` and an arbitrary field `h`, that
is, for `ξ(x) = β² x² / 2` (`MathlibExt.Probability.SherringtonKirkpatrick.skCovariance`): the
values of the Parisi functional over all admissible parameters have a greatest lower bound, and the
free energy converges to it.

## Main results

* `MathlibExt.Probability.ParisiFormulaWanted.tendsto_freeEnergy_parisi`: the Parisi formula for
  the Sherrington–Kirkpatrick model.

## Proof outline

The upper bound is Guerra's bound
`MathlibExt.Probability.ParisiFormulaWanted.freeEnergy_le_parisiFunctional`. The lower bound is
proved by contradiction from increments of the total expected log-partition function.

* **Comparison.** Gaussian Hamiltonians on a finite set with the same deterministic mean function
  and close covariances have close expected log-partition functions, by rotation and integration
  by parts.
* **Perturbation.** Small monomial Hamiltonians of degrees `1, …, P + 2` are added. Averages of
  second differences over a finite grid of coefficients telescope, which gives coefficients for
  which the fluctuations of these Hamiltonians are small and the increment from `N` to `N + 1`
  spins is small as well. Integration by parts turns small fluctuations into approximate
  Ghirlanda–Guerra identities.
* **Limit law.** By compactness the laws of the overlap arrays have a limit point that satisfies
  the Ghirlanda–Guerra identities exactly. Its overlaps are nonnegative and ultrametric: a pattern
  of positive probability could otherwise be extended by copies of its points until positive
  semidefiniteness fails.
* **Discretisation.** The overlaps are rounded down to multiples of `1 / k`. The Gaussian fields of
  the rounded array live on a tree, and the mean of `log (1 + X̄)` for the average `X̄` over many
  points tends to the value of the Parisi recursion, because both solve the same hierarchy of
  linear differential equations.
* **Conclusion.** The increment is at least the Parisi functional at the parameters given by the
  distribution function of the overlap, up to an error of order `1 / k`.

Source: M. Talagrand, *The Parisi formula*, Ann. of Math. 163 (2006), 221–263, Theorem 1.1 and
F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*, Comm. Math. Phys.
233 (2003), 1–12 (not read; unverified).
-/

namespace MathlibExt.Probability.ParisiFormulaWanted

namespace LowerBound

open MeasureTheory ProbabilityTheory Real Filter Topology
open MathlibExt.Probability.SherringtonKirkpatrick

/-! ### Gaussian fields on finite sets -/

/-- The standard Gaussian measure on `ι → ℝ`. -/
private noncomputable def stdG (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private instance instIsProbabilityMeasureStdG (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdG ι) := by
  unfold stdG
  infer_instance

/-- The dot product on `ι → ℝ`. -/
private def dotp {ι : Type*} [Fintype ι] (a g : ι → ℝ) : ℝ := ∑ i, a i * g i

/-- The `ℓ¹` norm of a vector. -/
private def sabs {ι : Type*} [Fintype ι] (g : ι → ℝ) : ℝ := ∑ i, |g i|

section Basic

variable {S ι κ : Type*} [Fintype S] [Fintype ι] [Fintype κ]

private theorem dotp_comm (a b : ι → ℝ) : dotp a b = dotp b a := by
  simp [dotp, mul_comm]

private theorem dotp_add_smul (a x v : ι → ℝ) (t : ℝ) :
    dotp a (x + t • v) = dotp a x + t * dotp a v := by
  simp only [dotp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dotp_single [DecidableEq ι] (a : ι → ℝ) (i : ι) :
    dotp a (Pi.single i 1) = a i := by
  simp [dotp, Pi.single_apply]

private theorem dotp_eq_sum_single [DecidableEq ι] (a v : ι → ℝ) :
    dotp a v = ∑ i, v i * dotp a (Pi.single i 1) := by
  simp only [dotp_single]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem dotp_elim (a : ι → ℝ) (b : κ → ℝ) (g : ι ⊕ κ → ℝ) :
    dotp (Sum.elim a b) g = dotp a (fun i => g (Sum.inl i)) + dotp b fun j => g (Sum.inr j) := by
  simp [dotp, Fintype.sum_sum_type]

private theorem dotp_smul_smul (r r' : ℝ) (a b : ι → ℝ) :
    dotp (r • a) (r' • b) = r * r' * dotp a b := by
  simp only [dotp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dotp_zero_left (a : ι → ℝ) : dotp 0 a = 0 := by simp [dotp]

private theorem dotp_zero_right (a : ι → ℝ) : dotp a 0 = 0 := by simp [dotp]

private theorem dotp_self_nonneg (a : ι → ℝ) : 0 ≤ dotp a a :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)

private theorem two_mul_dotp_le (a b : ι → ℝ) : 2 * dotp a b ≤ dotp a a + dotp b b := by
  simp only [dotp, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

private theorem sabs_nonneg (g : ι → ℝ) : 0 ≤ sabs g := Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_dotp_le (a g : ι → ℝ) : |dotp a g| ≤ sabs a * sabs g := by
  unfold dotp sabs
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => |g j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    (abs_nonneg _)

private theorem continuous_dotp (a : ι → ℝ) : Continuous (dotp a) := by
  unfold dotp
  fun_prop

private theorem continuous_dotp_right (g : ι → ℝ) : Continuous fun a : ι → ℝ => dotp a g := by
  unfold dotp
  fun_prop

private theorem measurable_dotp (a : ι → ℝ) : Measurable (dotp a) := (continuous_dotp a).measurable

private theorem hasDerivAt_dotp (a x v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => dotp a (x + t • v)) (dotp a v) t := by
  simp only [dotp_add_smul]
  simpa using ((hasDerivAt_id t).mul_const (dotp a v)).const_add (dotp a x)

private theorem memLp_sabs : MemLp (fun g : ι → ℝ => sabs g) 2 (stdG ι) := by
  unfold sabs
  refine memLp_finsetSum _ fun i _ => ?_
  have h : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  exact (h.comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)).abs

/-- Measurable functions of at most quadratic growth are Gaussian integrable. -/
private theorem integrable_of_growth {F : (ι → ℝ) → ℝ} (hF : AEStronglyMeasurable F (stdG ι))
    (C : ℝ) (h : ∀ g, |F g| ≤ C * (1 + sabs g) ^ 2) : Integrable F (stdG ι) := by
  have h1 : MemLp (fun g : ι → ℝ => 1 + sabs g) 2 (stdG ι) :=
    (memLp_const (1 : ℝ)).add memLp_sabs
  exact (h1.integrable_sq.const_mul C).mono' hF (ae_of_all _ h)

private theorem one_le_growth (g : ι → ℝ) : 1 ≤ (1 + sabs g) ^ 2 := by
  nlinarith [sabs_nonneg g]

private theorem sabs_le_growth (g : ι → ℝ) : sabs g ≤ (1 + sabs g) ^ 2 := by
  nlinarith [sabs_nonneg g]

private theorem integrable_dotp (a : ι → ℝ) : Integrable (dotp a) (stdG ι) := by
  refine integrable_of_growth (measurable_dotp a).aestronglyMeasurable (sabs a) fun g => ?_
  exact (abs_dotp_le a g).trans (mul_le_mul_of_nonneg_left (sabs_le_growth g) (sabs_nonneg a))

/-- The characteristic function of a centered Gaussian field depends only on its covariance. -/
private theorem charFun_field (a : S → ι → ℝ) (t : EuclideanSpace ℝ S) :
    charFun (((stdG ι).map fun g s => dotp (a s) g).map (WithLp.toLp 2)) t =
      Complex.exp (-((∑ s, ∑ s', t s * t s' * dotp (a s) (a s') : ℝ) : ℂ) / 2) := by
  have hm : Measurable fun (g : ι → ℝ) (s : S) => dotp (a s) g :=
    Measurable.of_eval fun s => measurable_dotp (a s)
  rw [Measure.map_map (WithLp.measurable_toLp 2 _) hm, charFun_apply,
    integral_map ((WithLp.measurable_toLp 2 _).comp hm).aemeasurable (by fun_prop)]
  have h1 : ∀ g : ι → ℝ, Complex.exp ((inner ℝ ((WithLp.toLp 2 ∘ fun (g : ι → ℝ) (s : S) =>
      dotp (a s) g) g) t : ℝ) * Complex.I) =
      ∏ i, Complex.exp (((∑ s, t s * a s i : ℝ) : ℂ) * ((g i : ℝ) : ℂ) * Complex.I) := by
    intro g
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    norm_cast
    simp only [Function.comp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotp,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [h1]
  rw [stdG, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun (i : ι) (x : ℝ) =>
    Complex.exp (((∑ s, t s * a s i : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have h2 : ∀ i : ι, ∫ x : ℝ, Complex.exp (((∑ s, t s * a s i : ℝ) : ℂ) * (x : ℂ) * Complex.I)
      ∂gaussianReal 0 1 = Complex.exp (-(((∑ s, t s * a s i) ^ 2 : ℝ) : ℂ) / 2) := by
    intro i
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [h2]
  rw [← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib]
  congr 2
  norm_cast
  simp only [dotp, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun i _ => by ring

omit [Fintype S] in
/-- Two centered Gaussian fields with the same covariance have the same law. -/
private theorem law_eq [Finite S] (a : S → ι → ℝ) (b : S → κ → ℝ)
    (h : ∀ s t, dotp (a s) (a t) = dotp (b s) (b t)) :
    (stdG ι).map (fun g s => dotp (a s) g) = (stdG κ).map (fun g s => dotp (b s) g) := by
  cases nonempty_fintype S
  have ha : Measurable fun (g : ι → ℝ) (s : S) => dotp (a s) g :=
    Measurable.of_eval fun s => measurable_dotp (a s)
  have hb : Measurable fun (g : κ → ℝ) (s : S) => dotp (b s) g :=
    Measurable.of_eval fun s => measurable_dotp (b s)
  have hL : Measurable (WithLp.toLp 2 : (S → ℝ) → EuclideanSpace ℝ S) :=
    WithLp.measurable_toLp 2 _
  have key : ((stdG ι).map fun g s => dotp (a s) g).map
      (WithLp.toLp 2 : (S → ℝ) → EuclideanSpace ℝ S) =
      ((stdG κ).map fun g s => dotp (b s) g).map (WithLp.toLp 2) := by
    refine Measure.ext_of_charFun ?_
    ext t
    rw [charFun_field, charFun_field]
    simp_rw [h]
  have h3 := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ S → S → ℝ)) key
  rw [Measure.map_map (WithLp.measurable_ofLp 2 _) hL,
    Measure.map_map (WithLp.measurable_ofLp 2 _) hL] at h3
  simpa [Function.comp_def] using h3

omit [Fintype S] in
/-- Expectations of functions of a centered Gaussian field depend only on its covariance. -/
private theorem integral_law_eq [Finite S] (a : S → ι → ℝ) (b : S → κ → ℝ)
    (h : ∀ s t, dotp (a s) (a t) = dotp (b s) (b t)) {F : (S → ℝ) → ℝ} (hF : Measurable F) :
    ∫ g, F (fun s => dotp (a s) g) ∂stdG ι = ∫ g, F (fun s => dotp (b s) g) ∂stdG κ := by
  have ha : Measurable fun (g : ι → ℝ) (s : S) => dotp (a s) g :=
    Measurable.of_eval fun s => measurable_dotp (a s)
  have hb : Measurable fun (g : κ → ℝ) (s : S) => dotp (b s) g :=
    Measurable.of_eval fun s => measurable_dotp (b s)
  rw [← integral_map (f := F) ha.aemeasurable hF.aestronglyMeasurable, law_eq a b h,
    integral_map hb.aemeasurable hF.aestronglyMeasurable]

private theorem integral_equiv (e : ι ≃ κ) {F : (ι → ℝ) → ℝ} (hF : Measurable F) :
    ∫ g, F g ∂stdG ι = ∫ x, F (fun i => x (e i)) ∂stdG κ := by
  classical
  have h := integral_law_eq (S := ι) (fun s => (Pi.single s 1 : ι → ℝ))
    (fun s => (Pi.single (e s) 1 : κ → ℝ)) (fun s t => by
      simp [dotp_single, Pi.single_apply]) hF
  simpa [dotp_comm _ _, dotp_single, dotp_comm (Pi.single _ _)] using h

/-- Gaussian integration by parts in a coordinate direction. -/
private theorem ibp_coord [DecidableEq ι] {F D : (ι → ℝ) → ℝ} (hF : Measurable F)
    (hD : Measurable D) {C K : ℝ} (hFb : ∀ x, |F x| ≤ C) (hDb : ∀ x, |D x| ≤ K) (i : ι)
    (hder : ∀ x, HasDerivAt (fun t : ℝ => F (x + t • Pi.single i 1)) (D x) 0) :
    ∫ g, g i * F g ∂stdG ι = ∫ g, D g ∂stdG ι := by
  set e := Fintype.equivFin ι
  have hr : Measurable fun (x : Fin (Fintype.card ι) → ℝ) (i : ι) => x (e i) := by fun_prop
  rw [integral_equiv e (by fun_prop), integral_equiv e hD]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFb 0)
  have h := integral_sub_mul_pi_gaussianReal (p := Fintype.card ι) (fun _ => 0) (e i)
    (h := fun x => F fun i => x (e i)) (dh := fun x => D fun i => x (e i))
    (ae_of_all _ fun x t => ?_) ?_ ?_
  · simpa [stdG] using h
  · have h1 := hder fun j => Function.update x (e i) t (e j)
    have h2 : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h3 := HasDerivAt.scomp (h := fun s : ℝ => s - t) t (by simpa using h1) h2
    simp only [one_smul] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Function.comp]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · exact (integrable_const K).mono' (hD.comp hr).aestronglyMeasurable (ae_of_all _ fun x => hDb _)
  · refine integrable_of_growth (ι := Fin _) ?_ C fun x => ?_
    · exact (((measurable_pi_apply (e i)).sub_const 0).mul (hF.comp hr)).aestronglyMeasurable
    · rw [sub_zero, abs_mul, mul_comm]
      have h1 : |x (e i)| ≤ sabs x :=
        Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
      exact mul_le_mul (hFb _) (h1.trans (sabs_le_growth x)) (abs_nonneg _) hC

/-- Gaussian integration by parts in an arbitrary direction. -/
private theorem ibp {F : (ι → ℝ) → ℝ} {D : (ι → ℝ) → (ι → ℝ) → ℝ} (hF : Measurable F)
    (hD : ∀ v, Measurable fun x => D x v) {C : ℝ} (hFb : ∀ x, |F x| ≤ C)
    (hDb : ∀ v, ∃ K, ∀ x, |D x v| ≤ K)
    (hder : ∀ x v, HasDerivAt (fun t : ℝ => F (x + t • v)) (D x v) 0)
    (hlin : ∀ [DecidableEq ι], ∀ x v, D x v = ∑ i, v i * D x (Pi.single i 1)) (v : ι → ℝ) :
    ∫ g, dotp v g * F g ∂stdG ι = ∫ g, D g v ∂stdG ι := by
  classical
  have hC : 0 ≤ C := (abs_nonneg _).trans (hFb 0)
  have h1 : ∀ i, Integrable (fun g : ι → ℝ => v i * (g i * F g)) (stdG ι) := fun i => by
    refine (integrable_of_growth (F := fun g : ι → ℝ => g i * F g)
      ((measurable_pi_apply i).mul hF).aestronglyMeasurable C fun x => ?_).const_mul _
    rw [abs_mul, mul_comm]
    have h1 : |x i| ≤ sabs x :=
      Finset.single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    exact mul_le_mul (hFb _) (h1.trans (sabs_le_growth x)) (abs_nonneg _) hC
  have h2 : ∀ i, Integrable (fun g : ι → ℝ => v i * D g (Pi.single i 1)) (stdG ι) := fun i => by
    obtain ⟨K, hK⟩ := hDb (Pi.single i 1)
    exact ((integrable_const K).mono' (hD _).aestronglyMeasurable
      (ae_of_all _ fun x => hK x)).const_mul _
  simp_rw [hlin _ v]
  rw [integral_finsetSum _ fun i _ => h2 i]
  have h3 : ∀ g : ι → ℝ, dotp v g * F g = ∑ i, v i * (g i * F g) := fun g => by
    simp only [dotp, Finset.sum_mul, mul_assoc]
  simp_rw [h3]
  rw [integral_finsetSum _ fun i _ => h1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨K, hK⟩ := hDb (Pi.single i 1)
  rw [integral_const_mul, integral_const_mul, ibp_coord hF (hD _) hFb hK i fun x => hder x _]

private theorem integral_dotp_sq (b : ι → ℝ) : ∫ g, dotp b g ^ 2 ∂stdG ι = dotp b b := by
  have h0 : dotp (fun _ : Unit => √(dotp b b)) (fun _ : Unit => √(dotp b b)) = dotp b b := by
    have h := Real.mul_self_sqrt (dotp_self_nonneg b)
    simpa [dotp] using h
  have h := integral_law_eq (S := Unit) (fun _ => b) (fun _ (_ : Unit) => √(dotp b b))
    (fun _ _ => h0.symm) (F := fun x => x () ^ 2) (by fun_prop)
  rw [h]
  have h1 : ∀ g : Unit → ℝ, dotp (fun _ : Unit => √(dotp b b)) g ^ 2 = dotp b b * g () ^ 2 := by
    intro g
    have h1 : dotp (fun _ : Unit => √(dotp b b)) g = √(dotp b b) * g () := by simp [dotp]
    rw [h1, mul_pow, Real.sq_sqrt (dotp_self_nonneg b)]
  simp_rw [h1]
  rw [integral_const_mul]
  have h2 : ∫ g : Unit → ℝ, g () ^ 2 ∂stdG Unit = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
    have hp := measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable (by fun_prop)]
    rfl
  have h3 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h4 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h4
    simpa using h4
  rw [h2, h3, mul_one]

end Basic

/-! ### Log-partition functions -/

section Lse

variable {S : Type*} [Fintype S]

/-- The log-partition function `log ∑ₛ exp (h s)`. -/
private noncomputable def lse (h : S → ℝ) : ℝ := Real.log (∑ s, Real.exp (h s))

/-- The Gibbs weights of `h`. -/
private noncomputable def sm (h : S → ℝ) (s : S) : ℝ := Real.exp (h s) / ∑ t, Real.exp (h t)

private theorem sm_nonneg (h : S → ℝ) (s : S) : 0 ≤ sm h s :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

private theorem sum_exp_pos [Nonempty S] (h : S → ℝ) : 0 < ∑ s, Real.exp (h s) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem sum_sm [Nonempty S] (h : S → ℝ) : ∑ s, sm h s = 1 := by
  simp only [sm, ← Finset.sum_div]
  exact div_self (sum_exp_pos h).ne'

private theorem sm_le_one [Nonempty S] (h : S → ℝ) (s : S) : sm h s ≤ 1 := by
  rw [← sum_sm h]
  exact Finset.single_le_sum (fun t _ => sm_nonneg h t) (Finset.mem_univ s)

private theorem abs_sum_sm_mul_le [Nonempty S] (h x : S → ℝ) {C : ℝ} (hx : ∀ s, |x s| ≤ C) :
    |∑ s, sm h s * x s| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ s, |sm h s * x s| ≤ ∑ s, sm h s * C := Finset.sum_le_sum fun s _ => by
        rw [abs_mul, abs_of_nonneg (sm_nonneg h s)]
        exact mul_le_mul_of_nonneg_left (hx s) (sm_nonneg h s)
    _ = C := by rw [← Finset.sum_mul, sum_sm, one_mul]

private theorem continuous_lse [Nonempty S] : Continuous (lse : (S → ℝ) → ℝ) := by
  unfold lse
  exact Continuous.log (by fun_prop) fun h => (sum_exp_pos h).ne'

private theorem continuous_sm [Nonempty S] (s : S) : Continuous fun h : S → ℝ => sm h s := by
  unfold sm
  exact Continuous.div (by fun_prop) (by fun_prop) fun h => (sum_exp_pos h).ne'

private theorem abs_lse_sub_le [Nonempty S] (h h' : S → ℝ) {C : ℝ} (hC : ∀ s, |h s - h' s| ≤ C) :
    |lse h - lse h'| ≤ C := by
  have key : ∀ u v : S → ℝ, (∀ s, |u s - v s| ≤ C) → lse u ≤ lse v + C := by
    intro u v huv
    unfold lse
    rw [Real.log_le_iff_le_exp (sum_exp_pos u), Real.exp_add, Real.exp_log (sum_exp_pos v),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (huv s)).2])
  rw [abs_sub_le_iff]
  have h1 := key h' h fun s => by rw [abs_sub_comm]; exact hC s
  exact ⟨by linarith [key h h' hC], by linarith⟩

private theorem hasDerivAt_sum_exp {h : ℝ → S → ℝ} {h' : S → ℝ} {t : ℝ}
    (hh : ∀ s, HasDerivAt (fun t => h t s) (h' s) t) :
    HasDerivAt (fun t => ∑ s, Real.exp (h t s)) (∑ s, Real.exp (h t s) * h' s) t :=
  HasDerivAt.fun_sum fun s _ => (hh s).exp

private theorem hasDerivAt_lse [Nonempty S] {h : ℝ → S → ℝ} {h' : S → ℝ} {t : ℝ}
    (hh : ∀ s, HasDerivAt (fun t => h t s) (h' s) t) :
    HasDerivAt (fun t => lse (h t)) (∑ s, sm (h t) s * h' s) t := by
  have h1 : HasDerivAt (fun t => lse (h t)) _ t :=
    (hasDerivAt_sum_exp hh).log (sum_exp_pos (h t)).ne'
  refine h1.congr_deriv ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by unfold sm; ring

private theorem hasDerivAt_sm [Nonempty S] {h : ℝ → S → ℝ} {h' : S → ℝ} {t : ℝ}
    (hh : ∀ s, HasDerivAt (fun t => h t s) (h' s) t) (s : S) :
    HasDerivAt (fun t => sm (h t) s) (sm (h t) s * (h' s - ∑ r, sm (h t) r * h' r)) t := by
  have h0 := (sum_exp_pos (h t)).ne'
  have h1 := ((hh s).exp).div (hasDerivAt_sum_exp hh) h0
  refine h1.congr_deriv ?_
  have h2 : ∑ r, sm (h t) r * h' r = (∑ r, Real.exp (h t r) * h' r) / ∑ r, Real.exp (h t r) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by unfold sm; ring
  rw [h2]
  unfold sm
  field_simp

end Lse

section Comparison

variable {S ι κ : Type*} [Fintype S] [Nonempty S] [Fintype ι] [Fintype κ]

private theorem sabs_inl_le (g : ι ⊕ κ → ℝ) : sabs (fun i => g (Sum.inl i)) ≤ sabs g := by
  simp only [sabs, Fintype.sum_sum_type]
  linarith [Finset.sum_nonneg fun (j : κ) (_ : j ∈ Finset.univ) => abs_nonneg (g (Sum.inr j))]

private theorem sabs_inr_le (g : ι ⊕ κ → ℝ) : sabs (fun i => g (Sum.inr i)) ≤ sabs g := by
  simp only [sabs, Fintype.sum_sum_type]
  linarith [Finset.sum_nonneg fun (j : ι) (_ : j ∈ Finset.univ) => abs_nonneg (g (Sum.inl j))]

private theorem dotp_smul_left (r : ℝ) (a g : ι → ℝ) : dotp (r • a) g = r * dotp a g := by
  simpa using dotp_smul_smul r 1 a g

/-- The rotated field between `a` (at angle `0`) and `b` (at angle `π / 2`). -/
private noncomputable def rot (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s : S) : ι ⊕ κ → ℝ :=
  Sum.elim (Real.cos θ • a s) (Real.sin θ • b s)

/-- The angular derivative of `rot`. -/
private noncomputable def rot' (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s : S) : ι ⊕ κ → ℝ :=
  Sum.elim ((-Real.sin θ) • a s) (Real.cos θ • b s)

omit [Fintype S] [Nonempty S] in
private theorem dotp_rot (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s : S) (g : ι ⊕ κ → ℝ) :
    dotp (rot a b θ s) g = Real.cos θ * dotp (a s) (fun i => g (Sum.inl i)) +
      Real.sin θ * dotp (b s) fun j => g (Sum.inr j) := by
  rw [rot, dotp_elim, dotp_smul_left, dotp_smul_left]

omit [Fintype S] [Nonempty S] in
private theorem dotp_rot' (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s : S) (g : ι ⊕ κ → ℝ) :
    dotp (rot' a b θ s) g = -Real.sin θ * dotp (a s) (fun i => g (Sum.inl i)) +
      Real.cos θ * dotp (b s) fun j => g (Sum.inr j) := by
  rw [rot', dotp_elim, dotp_smul_left, dotp_smul_left]

omit [Fintype S] [Nonempty S] in
private theorem hasDerivAt_dotp_rot (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s : S)
    (g : ι ⊕ κ → ℝ) : HasDerivAt (fun θ => dotp (rot a b θ s) g) (dotp (rot' a b θ s) g) θ := by
  simp only [dotp_rot, dotp_rot']
  exact ((Real.hasDerivAt_cos θ).mul_const _).add ((Real.hasDerivAt_sin θ).mul_const _)

omit [Fintype S] [Nonempty S] in
private theorem dotp_rot_rot (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s t : S) :
    dotp (rot a b θ s) (rot a b θ t) =
      Real.cos θ ^ 2 * dotp (a s) (a t) + Real.sin θ ^ 2 * dotp (b s) (b t) := by
  rw [dotp_rot]
  simp only [rot, Sum.elim_inl, Sum.elim_inr]
  have h1 := dotp_smul_smul 1 (Real.cos θ) (a s) (a t)
  have h2 := dotp_smul_smul 1 (Real.sin θ) (b s) (b t)
  simp only [one_smul, one_mul] at h1 h2
  change Real.cos θ * dotp (a s) (Real.cos θ • a t) + Real.sin θ * dotp (b s) (Real.sin θ • b t) = _
  rw [h1, h2]
  ring

omit [Fintype S] [Nonempty S] in
private theorem dotp_rot_rot' (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s t : S) :
    dotp (rot a b θ s) (rot' a b θ t) =
      Real.cos θ * Real.sin θ * (dotp (b s) (b t) - dotp (a s) (a t)) := by
  rw [dotp_rot]
  simp only [rot', Sum.elim_inl, Sum.elim_inr]
  have h1 := dotp_smul_smul 1 (-Real.sin θ) (a s) (a t)
  have h2 := dotp_smul_smul 1 (Real.cos θ) (b s) (b t)
  simp only [one_smul, one_mul] at h1 h2
  change Real.cos θ * dotp (a s) ((-Real.sin θ) • a t) +
    Real.sin θ * dotp (b s) (Real.cos θ • b t) = _
  rw [h1, h2]
  ring

omit [Fintype S] [Nonempty S] in
private theorem dotp_rot'_rot' (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s t : S) :
    dotp (rot' a b θ s) (rot' a b θ t) =
      Real.sin θ ^ 2 * dotp (a s) (a t) + Real.cos θ ^ 2 * dotp (b s) (b t) := by
  rw [dotp_rot']
  simp only [rot', Sum.elim_inl, Sum.elim_inr]
  have h1 := dotp_smul_smul 1 (-Real.sin θ) (a s) (a t)
  have h2 := dotp_smul_smul 1 (Real.cos θ) (b s) (b t)
  simp only [one_smul, one_mul] at h1 h2
  change -Real.sin θ * dotp (a s) ((-Real.sin θ) • a t) +
    Real.cos θ * dotp (b s) (Real.cos θ • b t) = _
  rw [h1, h2]
  ring

omit [Fintype S] [Nonempty S] in
private theorem abs_dotp_rot'_le (a : S → ι → ℝ) (b : S → κ → ℝ) (θ : ℝ) (s : S)
    (g : ι ⊕ κ → ℝ) : |dotp (rot' a b θ s) g| ≤ (sabs (a s) + sabs (b s)) * sabs g := by
  rw [dotp_rot', add_mul]
  have h1 := (abs_dotp_le (a s) fun i => g (Sum.inl i)).trans
    (mul_le_mul_of_nonneg_left (sabs_inl_le g) (sabs_nonneg _))
  have h2 := (abs_dotp_le (b s) fun i => g (Sum.inr i)).trans
    (mul_le_mul_of_nonneg_left (sabs_inr_le g) (sabs_nonneg _))
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans h1
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans h2

/-- Lipschitz composites of a Gaussian field have linear growth. -/
private theorem integrable_lse {F : S → ℝ → ℝ} (hc : ∀ s, Continuous (F s))
    (hF : ∀ s x, |F s x - F s 0| ≤ |x|) (a : S → ι → ℝ) :
    Integrable (fun g => lse fun s => F s (dotp (a s) g)) (stdG ι) := by
  have hcont : Continuous fun g : ι → ℝ => lse fun s => F s (dotp (a s) g) :=
    continuous_lse.comp (continuous_pi fun s => (hc s).comp (continuous_dotp (a s)))
  set A := ∑ s, sabs (a s) with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun s _ => sabs_nonneg _
  refine integrable_of_growth hcont.aestronglyMeasurable (|lse fun s => F s 0| + A) fun g => ?_
  have h1 : |(lse fun s => F s (dotp (a s) g)) - lse fun s => F s 0| ≤ A * sabs g := by
    refine abs_lse_sub_le _ _ fun s => (hF s _).trans ((abs_dotp_le _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun s => sabs (a s)) (fun s _ => sabs_nonneg _)
        (Finset.mem_univ s)) (sabs_nonneg g)
  have h2 : |lse fun s => F s (dotp (a s) g)| ≤ |lse fun s => F s 0| + A * sabs g := by
    have := abs_sub_abs_le_abs_sub (lse fun s => F s (dotp (a s) g)) (lse fun s => F s 0)
    linarith
  refine h2.trans ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_growth g))
    (mul_le_mul_of_nonneg_left (sabs_le_growth g) hA0)

/-- **Comparison of Gaussian fields.** If two centered Gaussian fields on a finite set have
covariances within `δ`, then for `C²` composites with `|F'|, |F''| ≤ 1`, the expected
log-partition functions differ by at most `3 δ`. -/
private theorem comparison {F F' F'' : S → ℝ → ℝ} (h1 : ∀ s x, HasDerivAt (F s) (F' s x) x)
    (h2 : ∀ s x, HasDerivAt (F' s) (F'' s x) x) (hc : ∀ s, Continuous (F'' s))
    (b1 : ∀ s x, |F' s x| ≤ 1) (b2 : ∀ s x, |F'' s x| ≤ 1) (a : S → ι → ℝ) (b : S → κ → ℝ)
    {δ : ℝ} (hδ : ∀ s t, |dotp (a s) (a t) - dotp (b s) (b t)| ≤ δ) :
    |∫ g, (lse fun s => F s (dotp (a s) g)) ∂stdG ι -
      ∫ g, (lse fun s => F s (dotp (b s) g)) ∂stdG κ| ≤ 3 * δ := by
  have hcF : ∀ s, Continuous (F s) := fun s =>
    continuous_iff_continuousAt.2 fun x => (h1 s x).continuousAt
  have hcF' : ∀ s, Continuous (F' s) := fun s =>
    continuous_iff_continuousAt.2 fun x => (h2 s x).continuousAt
  have hLip : ∀ s x, |F s x - F s 0| ≤ |x| := fun s x => by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := F s) (f' := F' s) (C := 1)
      (s := Set.univ) (fun x _ => (h1 s x).hasDerivWithinAt) (fun x _ => b1 s x) convex_univ
      (Set.mem_univ 0) (Set.mem_univ x)
    simpa using this
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ (Classical.arbitrary S) (Classical.arbitrary S))
  have hcA : ∀ θ, Continuous fun (g : ι ⊕ κ → ℝ) (s : S) => F s (dotp (rot a b θ s) g) :=
    fun θ => continuous_pi fun s => (hcF s).comp (continuous_dotp _)
  set Φ : ℝ → ℝ := fun θ => ∫ g, (lse fun s => F s (dotp (rot a b θ s) g)) ∂stdG (ι ⊕ κ) with hΦ
  set A := ∑ s, (sabs (a s) + sabs (b s)) with hA
  have hder : ∀ θ, HasDerivAt Φ (∫ g, ∑ s, sm (fun s => F s (dotp (rot a b θ s) g)) s *
      (F' s (dotp (rot a b θ s) g) * dotp (rot' a b θ s) g) ∂stdG (ι ⊕ κ)) θ := by
    intro θ
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdG (ι ⊕ κ))
      (F := fun θ g => lse fun s => F s (dotp (rot a b θ s) g))
      (F' := fun θ g => ∑ s, sm (fun s => F s (dotp (rot a b θ s) g)) s *
        (F' s (dotp (rot a b θ s) g) * dotp (rot' a b θ s) g))
      (bound := fun g => A * sabs g)
      Filter.univ_mem (Eventually.of_forall fun θ => ?_) ?_ ?_ (ae_of_all _ fun g θ _ => ?_) ?_
      (ae_of_all _ fun g θ _ => ?_)).2
    · exact (continuous_lse.comp (hcA θ)).aestronglyMeasurable
    · exact integrable_lse hcF hLip _
    · refine Continuous.aestronglyMeasurable (continuous_finsetSum _ fun s _ => ?_)
      exact ((continuous_sm s).comp (hcA θ)).mul
        (((hcF' s).comp (continuous_dotp _)).mul (continuous_dotp _))
    · rw [Real.norm_eq_abs, hA, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (sm_nonneg _ _)]
      calc _ ≤ 1 * (1 * |dotp (rot' a b θ s) g|) :=
            mul_le_mul (sm_le_one _ _) (mul_le_mul_of_nonneg_right (b1 _ _) (abs_nonneg _))
              (by positivity) zero_le_one
        _ ≤ _ := by simpa using abs_dotp_rot'_le a b θ s g
    · exact ((memLp_sabs (ι := ι ⊕ κ)).integrable (by norm_num)).const_mul A
    · exact hasDerivAt_lse fun s => (h1 s _).comp θ (hasDerivAt_dotp_rot a b θ s g)
  have hbound : ∀ θ, |∫ g, ∑ s, sm (fun s => F s (dotp (rot a b θ s) g)) s *
      (F' s (dotp (rot a b θ s) g) * dotp (rot' a b θ s) g) ∂stdG (ι ⊕ κ)| ≤ 3 / 2 * δ := by
    intro θ
    set u : (ι ⊕ κ → ℝ) → S → ℝ := fun g s => dotp (rot a b θ s) g with hu
    set p : (ι ⊕ κ → ℝ) → S → ℝ := fun g => sm fun s => F s (u g s) with hp
    set D : S → (ι ⊕ κ → ℝ) → (ι ⊕ κ → ℝ) → ℝ := fun s g v =>
      p g s * (F' s (u g s) * dotp (rot a b θ s) v -
        ∑ r, p g r * (F' r (u g r) * dotp (rot a b θ r) v)) * F' s (u g s) +
      p g s * (F'' s (u g s) * dotp (rot a b θ s) v) with hD
    have hcu : ∀ s, Continuous fun g => u g s := fun s => continuous_dotp _
    have hcp : ∀ s, Continuous fun g => p g s := fun s => (continuous_sm s).comp (hcA θ)
    have hcD : ∀ s v, Continuous fun g => D s g v := by
      intro s v
      refine Continuous.add (Continuous.mul (Continuous.mul (hcp s) (Continuous.sub ?_ ?_)) ?_) ?_
      · exact ((hcF' s).comp (hcu s)).mul continuous_const
      · exact continuous_finsetSum _ fun r _ => (hcp r).mul
          (((hcF' r).comp (hcu r)).mul continuous_const)
      · exact (hcF' s).comp (hcu s)
      · exact (hcp s).mul (((hc s).comp (hcu s)).mul continuous_const)
    have hDle : ∀ v K, (∀ r, |dotp (rot a b θ r) v| ≤ K) → ∀ s g,
        |D s g v| ≤ p g s * (3 * K) := by
      intro v K hK s g
      have hp0 : 0 ≤ p g s := sm_nonneg _ _
      have hF' : ∀ r, |F' r (u g r) * dotp (rot a b θ r) v| ≤ K := fun r => by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (b1 _ _)).trans (hK r)
      have hF'' : |F'' s (u g s) * dotp (rot a b θ s) v| ≤ K := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (b2 _ _)).trans (hK s)
      have hs : |∑ r, p g r * (F' r (u g r) * dotp (rot a b θ r) v)| ≤ K :=
        abs_sum_sm_mul_le _ _ hF'
      have hk0 : 0 ≤ K := (abs_nonneg _).trans (hK s)
      have h3 : |(F' s (u g s) * dotp (rot a b θ s) v -
          ∑ r, p g r * (F' r (u g r) * dotp (rot a b θ r) v)) * F' s (u g s)| ≤ 2 * K := by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (b1 _ _)).trans ?_
        exact (abs_sub _ _).trans (by linarith [hF' s])
      have h4 : D s g v = p g s * ((F' s (u g s) * dotp (rot a b θ s) v -
          ∑ r, p g r * (F' r (u g r) * dotp (rot a b θ r) v)) * F' s (u g s) +
          F'' s (u g s) * dotp (rot a b θ s) v) := by
        simp only [hD]; ring
      rw [h4, abs_mul, abs_of_nonneg hp0]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) hp0
    have hibp : ∀ s, ∫ g, dotp (rot' a b θ s) g * (p g s * F' s (u g s)) ∂stdG (ι ⊕ κ) =
        ∫ g, D s g (rot' a b θ s) ∂stdG (ι ⊕ κ) := by
      intro s
      refine ibp (C := 1) ((hcp s).mul ((hcF' s).comp (hcu s))).measurable
        (fun v => (hcD s v).measurable) (fun g => ?_) (fun v => ?_) (fun g v => ?_)
        (fun g v => ?_) _
      · change |p g s * F' s (u g s)| ≤ 1
        rw [abs_mul, abs_of_nonneg (sm_nonneg _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sm_le_one _ _)).trans (b1 _ _)
      · refine ⟨3 * (∑ r, |dotp (rot a b θ r) v|), fun g => ?_⟩
        have hK : ∀ r, |dotp (rot a b θ r) v| ≤ ∑ r, |dotp (rot a b θ r) v| := fun r =>
          Finset.single_le_sum (f := fun r => |dotp (rot a b θ r) v|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ r)
        refine (hDle v _ hK s g).trans (mul_le_of_le_one_left ?_ (sm_le_one _ _))
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · have hu' : ∀ r, HasDerivAt (fun t : ℝ => u (g + t • v) r) (dotp (rot a b θ r) v) 0 :=
          fun r => hasDerivAt_dotp _ _ _ _
        have hu0 : ∀ r, u (g + (0 : ℝ) • v) r = u g r := fun r => by simp
        have h5 : ∀ r, HasDerivAt (fun t : ℝ => F r (u (g + t • v) r))
            (F' r (u g r) * dotp (rot a b θ r) v) 0 := fun r => by
          have := h1 r (u (g + (0 : ℝ) • v) r)
          rw [hu0] at this
          exact HasDerivAt.comp (h₂ := F r) 0 (by rw [hu0]; exact this) (hu' r)
        have h6 : HasDerivAt (fun t : ℝ => F' s (u (g + t • v) s))
            (F'' s (u g s) * dotp (rot a b θ s) v) 0 := by
          have := h2 s (u (g + (0 : ℝ) • v) s)
          rw [hu0] at this
          exact HasDerivAt.comp (h₂ := F' s) 0 (by rw [hu0]; exact this) (hu' s)
        have h7 := (hasDerivAt_sm h5 s).mul h6
        simp only [hu0] at h7
        exact h7
      · have hl : ∀ r, dotp (rot a b θ r) v = ∑ i, v i * dotp (rot a b θ r) (Pi.single i 1) :=
          fun r => dotp_eq_sum_single _ _
        have hs : ∑ r, p g r * (F' r (u g r) * dotp (rot a b θ r) v) =
            ∑ i, v i * ∑ r, p g r * (F' r (u g r) * dotp (rot a b θ r) (Pi.single i 1)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hl r, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        simp only [hD]
        rw [hs, hl s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    have hcov : ∀ s r, |dotp (rot a b θ r) (rot' a b θ s)| ≤ δ / 2 := by
      intro s r
      rw [dotp_rot_rot', abs_mul, abs_sub_comm]
      have h8 : |Real.cos θ * Real.sin θ| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ - Real.cos θ),
          sq_nonneg (Real.sin θ + Real.cos θ)]
      calc _ ≤ 1 / 2 * δ := mul_le_mul h8 (hδ _ _) (abs_nonneg _) (by norm_num)
        _ = δ / 2 := by ring
    have hint1 : ∀ s, Integrable (fun g => dotp (rot' a b θ s) g * (p g s * F' s (u g s)))
        (stdG (ι ⊕ κ)) := by
      intro s
      refine integrable_of_growth ((continuous_dotp _).mul
        ((hcp s).mul ((hcF' s).comp (hcu s)))).aestronglyMeasurable
        (sabs (rot' a b θ s)) fun g => ?_
      rw [abs_mul]
      have h9 : |p g s * F' s (u g s)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (sm_nonneg _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sm_le_one _ _)).trans (b1 _ _)
      exact ((mul_le_of_le_one_right (abs_nonneg _) h9).trans (abs_dotp_le _ _)).trans
        (mul_le_mul_of_nonneg_left (sabs_le_growth g) (sabs_nonneg _))
    have hint2 : ∀ s, Integrable (fun g => D s g (rot' a b θ s)) (stdG (ι ⊕ κ)) := by
      intro s
      refine (integrable_const (3 * (δ / 2))).mono' (hcD s _).aestronglyMeasurable
        (ae_of_all _ fun g => ?_)
      exact (hDle _ _ (hcov s) s g).trans (mul_le_of_le_one_left (by positivity) (sm_le_one _ _))
    have h10 : ∫ g, ∑ s, sm (fun s => F s (dotp (rot a b θ s) g)) s *
        (F' s (dotp (rot a b θ s) g) * dotp (rot' a b θ s) g) ∂stdG (ι ⊕ κ) =
        ∫ g, ∑ s, D s g (rot' a b θ s) ∂stdG (ι ⊕ κ) := by
      rw [integral_finsetSum _ fun s _ => hint2 s]
      simp_rw [← hibp]
      rw [← integral_finsetSum _ fun s _ => hint1 s]
      refine integral_congr_ae (ae_of_all _ fun g => Finset.sum_congr rfl fun s _ => ?_)
      simp only [hp, hu]
      ring
    rw [h10]
    have h11 : ∀ g, ‖∑ s, D s g (rot' a b θ s)‖ ≤ 3 / 2 * δ := by
      intro g
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ s, p g s * (3 * (δ / 2)) := Finset.sum_le_sum fun s _ => hDle _ _ (hcov s) s g
        _ = 3 / 2 * δ := by rw [← Finset.sum_mul, sum_sm]; ring
    simpa using norm_integral_le_of_norm_le_const (μ := stdG (ι ⊕ κ)) (ae_of_all _ h11)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Φ) (C := 3 / 2 * δ)
    (s := Set.univ) (fun x _ => (hder x).hasDerivWithinAt) (fun x _ => hbound x) convex_univ
    (Set.mem_univ 0) (Set.mem_univ (π / 2))
  have hmeas : Measurable fun x : S → ℝ => lse fun s => F s (x s) :=
    (continuous_lse.comp (continuous_pi fun s => (hcF s).comp (continuous_apply s))).measurable
  have hΦ0 : Φ 0 = ∫ g, (lse fun s => F s (dotp (a s) g)) ∂stdG ι :=
    integral_law_eq (S := S) (F := fun x => lse fun s => F s (x s)) (rot a b 0) a
      (fun s t => by rw [dotp_rot_rot]; simp) hmeas
  have hΦ1 : Φ (π / 2) = ∫ g, (lse fun s => F s (dotp (b s) g)) ∂stdG κ :=
    integral_law_eq (S := S) (F := fun x => lse fun s => F s (x s)) (rot a b (π / 2)) b
      (fun s t => by rw [dotp_rot_rot]; simp) hmeas
  rw [← hΦ0, ← hΦ1, abs_sub_comm, ← Real.norm_eq_abs]
  refine hmv.trans ?_
  rw [sub_zero, Real.norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith [Real.pi_le_four]

/-- The comparison lemma for log-partition functions of Gaussian Hamiltonians. -/
private theorem comparison_linear (c : S → ℝ) (a : S → ι → ℝ) (b : S → κ → ℝ) {δ : ℝ}
    (hδ : ∀ s t, |dotp (a s) (a t) - dotp (b s) (b t)| ≤ δ) :
    |∫ g, (lse fun s => c s + dotp (a s) g) ∂stdG ι -
      ∫ g, (lse fun s => c s + dotp (b s) g) ∂stdG κ| ≤ 3 * δ :=
  comparison (F := fun s x => c s + x) (F' := fun _ _ => 1) (F'' := fun _ _ => 0)
    (fun s x => (hasDerivAt_id x).const_add (c s)) (fun _ x => hasDerivAt_const x 1)
    (fun _ => continuous_const) (by simp) (by simp) a b hδ

end Comparison

/-! ### Replica averages -/

section Replicas

variable {S : Type*} [Fintype S] [Nonempty S] {M : ℕ}

/-- The weight of a list of independent replicas. -/
private noncomputable def wt (H : S → ℝ) (σ : Fin M → S) : ℝ := ∏ l, sm H (σ l)

omit [Nonempty S] in
private theorem wt_nonneg (H : S → ℝ) (σ : Fin M → S) : 0 ≤ wt H σ :=
  Finset.prod_nonneg fun _ _ => sm_nonneg _ _

private theorem wt_le_one (H : S → ℝ) (σ : Fin M → S) : wt H σ ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => sm_nonneg _ _) fun _ _ => sm_le_one _ _

private theorem sum_wt (H : S → ℝ) : ∑ σ : Fin M → S, wt H σ = 1 := by
  classical
  have h := (Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset S))
    fun _ s => sm H s).symm
  simp only [sum_sm, Finset.prod_const_one, Fintype.piFinset_univ] at h
  exact h

private theorem continuous_wt (σ : Fin M → S) : Continuous fun H : S → ℝ => wt H σ :=
  continuous_finsetProd _ fun l _ => continuous_sm (σ l)

/-- Resampling one replica does not change a replica average. -/
private theorem sum_wt_resample [DecidableEq (Fin M)] (H : S → ℝ) (i : Fin M)
    (h : (Fin M → S) → ℝ) :
    ∑ σ, wt H σ * h σ = ∑ σ, wt H σ * ∑ τ, sm H τ * h (Function.update σ i τ) := by
  have h1 : ∀ (σ : Fin M → S) (τ : S), wt H σ * sm H τ =
      wt H (Function.update σ i τ) * sm H (σ i) := by
    intro σ τ
    unfold wt
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ : Finset (Fin M)) _ (Finset.mem_univ i),
      Function.update_self]
    have h2 : ∏ l ∈ Finset.univ.erase i, sm H (Function.update σ i τ l) =
        ∏ l ∈ Finset.univ.erase i, sm H (σ l) :=
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [h2]
    ring
  let e : (Fin M → S) × S ≃ (Fin M → S) × S :=
    { toFun := fun x => (Function.update x.1 i x.2, x.1 i)
      invFun := fun x => (Function.update x.1 i x.2, x.1 i)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h3 : ∑ x : (Fin M → S) × S, wt H x.1 * sm H x.2 * h x.1 =
      ∑ x : (Fin M → S) × S, wt H x.1 * sm H x.2 * h (Function.update x.1 i x.2) := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    change wt H (Function.update x.1 i x.2) * sm H (x.1 i) * h (Function.update x.1 i x.2) = _
    rw [← h1]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h3
  calc _ = ∑ σ : Fin M → S, ∑ τ, wt H σ * sm H τ * h σ := Finset.sum_congr rfl fun σ _ => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sm, mul_one]
    _ = _ := h3.trans (Finset.sum_congr rfl fun σ _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring)

/-- The marginal of one replica. -/
private theorem sum_wt_marginal (H : S → ℝ) (i : Fin M) (h : S → ℝ) :
    ∑ σ : Fin M → S, wt H σ * h (σ i) = ∑ s, sm H s * h s := by
  rw [sum_wt_resample H i]
  simp only [Function.update_self]
  rw [← Finset.sum_mul, sum_wt, one_mul]

omit [Nonempty S] in
/-- Replica averages are invariant under permutations. -/
private theorem sum_wt_perm (H : S → ℝ) (e : Equiv.Perm (Fin M)) (h : (Fin M → S) → ℝ) :
    ∑ σ : Fin M → S, wt H σ * h (σ ∘ e) = ∑ σ, wt H σ * h σ := by
  rw [← Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl S)) fun σ => wt H σ * h σ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (Equiv.arrowCongr e.symm (Equiv.refl S)) σ = σ ∘ e := by
    ext x
    simp [Equiv.arrowCongr]
  rw [h1]
  congr 1
  exact (Equiv.prod_comp e fun l => sm H (σ l)).symm

/-- The gradient inequality for the log-partition function. -/
private theorem lse_ge (u w : S → ℝ) : lse w + ∑ s, sm w s * (u s - w s) ≤ lse u := by
  have h1 : ∑ s, sm w s * (u s - w s) ≤ Real.log (∑ s, sm w s * Real.exp (u s - w s)) := by
    rw [Real.le_log_iff_exp_le]
    · have h2 := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun s => sm w s)
        (p := fun s => u s - w s) (fun s _ => sm_nonneg w s) (sum_sm w) (fun _ _ => Set.mem_univ _)
      simpa using h2
    · refine Finset.sum_pos (fun s _ => mul_pos ?_ (Real.exp_pos _)) Finset.univ_nonempty
      exact div_pos (Real.exp_pos _) (sum_exp_pos w)
  have h3 : ∑ s, sm w s * Real.exp (u s - w s) = (∑ s, Real.exp (u s)) / ∑ s, Real.exp (w s) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold sm
    rw [Real.exp_sub]
    field_simp
  rw [h3, Real.log_div (sum_exp_pos u).ne' (sum_exp_pos w).ne'] at h1
  unfold lse
  linarith

/-- Exponential moments of the Gibbs measure equal `exp` of differences of log-partition
functions. -/
private theorem sum_sm_exp (u w : S → ℝ) :
    ∑ s, sm w s * Real.exp (u s) = Real.exp (lse (fun s => w s + u s) - lse w) := by
  unfold lse
  rw [Real.exp_sub, Real.exp_log (sum_exp_pos _), Real.exp_log (sum_exp_pos _), Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold sm
  rw [Real.exp_add]
  ring

end Replicas

/-- The logarithmic derivative of a product. -/
private theorem hasDerivAt_prod_log {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {ψ : α → ℝ} {t : ℝ}
    (h : ∀ i ∈ s, HasDerivAt (f i) (f i t * ψ i) t) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t) ((∏ i ∈ s, f i t) * ∑ i ∈ s, ψ i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℝ)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ((h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).congr_deriv ?_
    ring

/-! ### Concentration of log-partition functions -/

section Concentration

variable {S ι κ : Type*} [Fintype S] [Nonempty S] [Fintype ι] [Fintype κ]

private theorem integral_sum_split {F : (ι ⊕ κ → ℝ) → ℝ} (hF : Integrable F (stdG (ι ⊕ κ))) :
    ∫ g, F g ∂stdG (ι ⊕ κ) = ∫ x, ∫ y, F (Sum.elim x y) ∂stdG κ ∂stdG ι := by
  have hp := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : ι ⊕ κ => ℝ)
    fun _ => gaussianReal 0 1
  have h1 : ∀ p : (ι → ℝ) × (κ → ℝ),
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ).symm p = Sum.elim p.1 p.2 := by
    intro p
    ext i
    cases i <;> rfl
  have h2 := hp.integral_comp (MeasurableEquiv.measurableEmbedding _) F
  have h3 := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  unfold stdG
  rw [← h2]
  refine (integral_prod _ h3).trans ?_
  simp only [Function.comp, h1]

private theorem lin_growth (c : S → ℝ) (a : S → ι → ℝ) :
    Integrable (fun g => lse fun s => c s + dotp (a s) g) (stdG ι) :=
  integrable_lse (F := fun s x => c s + x) (fun s => by fun_prop) (fun s x => by simp) a

omit [Fintype S] [Nonempty S] in
private theorem continuous_ham (c : S → ℝ) (a : S → ι → ℝ) :
    Continuous fun (g : ι → ℝ) (s : S) => c s + dotp (a s) g :=
  continuous_pi fun _s => continuous_const.add (continuous_dotp _)

omit [Nonempty S] in
private theorem dotp_sum_smul (p : S → ℝ) (a : S → ι → ℝ) (w : ι → ℝ) :
    dotp (∑ s, p s • a s) w = ∑ s, p s * dotp (a s) w := by
  simp only [dotp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

omit [Nonempty S] in
private theorem dotp_sum_smul_self_le (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hp1 : ∑ s, p s = 1)
    (a : S → ι → ℝ) {L : ℝ} (ha : ∀ s, dotp (a s) (a s) ≤ L) :
    dotp (∑ s, p s • a s) (∑ s, p s • a s) ≤ L := by
  have h1 : dotp (∑ s, p s • a s) (∑ s, p s • a s) =
      ∑ s, ∑ t, p s * p t * dotp (a s) (a t) := by
    rw [dotp_sum_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [dotp_comm, dotp_sum_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [dotp_comm (a t)]; ring
  rw [h1]
  calc _ ≤ ∑ s, ∑ t, p s * p t * L := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp s) (hp t))
        linarith [two_mul_dotp_le (a s) (a t), ha s, ha t]
    _ = L := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hp1, one_mul, mul_one]

/-- The derivative of the rotated log-partition function has first absolute moment at most `L`
(proved via a second-moment bound of `L²`). -/
private theorem integral_rot_deriv_le (c : S → ℝ) (a : S → ι → ℝ) {L : ℝ} (hL : 0 < L)
    (ha : ∀ s, dotp (a s) (a s) ≤ L ^ 2) (θ : ℝ) :
    ∫ g, |∑ s, sm (fun s => c s + dotp (rot a a θ s) g) s * dotp (rot' a a θ s) g|
      ∂stdG (ι ⊕ ι) ≤ L := by
  set F : (S × Bool → ℝ) → ℝ := fun y => (∑ s, sm (fun s => c s + y (s, false)) s *
    y (s, true)) ^ 2 with hF
  have hFc : Continuous F := by
    refine (continuous_finsetSum _ fun s _ => Continuous.mul ?_
      (continuous_apply (s, true))).pow 2
    have h1 : Continuous fun (y : S × Bool → ℝ) (s : S) => c s + y (s, false) := by fun_prop
    exact (continuous_sm s).comp h1
  set A : ℝ → S × Bool → ι ⊕ ι → ℝ := fun θ x => if x.2 then rot' a a θ x.1 else rot a a θ x.1
    with hA
  have hcov : ∀ x y, dotp (A θ x) (A θ y) = dotp (A 0 x) (A 0 y) := by
    have h0 : ∀ s t, dotp (rot' a a θ s) (rot a a θ t) = 0 := fun s t => by
      rw [dotp_comm, dotp_rot_rot', sub_self, mul_zero]
    have h0' : ∀ s t, dotp (rot' a a 0 s) (rot a a 0 t) = 0 := fun s t => by
      rw [dotp_comm, dotp_rot_rot', sub_self, mul_zero]
    have h1 := Real.sin_sq_add_cos_sq θ
    rintro ⟨s, x⟩ ⟨t, y⟩
    cases x <;> cases y <;> simp only [hA, ite_true, Bool.false_eq_true, ite_false]
    · rw [dotp_rot_rot, dotp_rot_rot]
      simp only [Real.cos_zero, Real.sin_zero]
      linear_combination dotp (a s) (a t) * h1
    · rw [dotp_rot_rot', dotp_rot_rot', sub_self, mul_zero, mul_zero]
    · rw [h0, h0']
    · rw [dotp_rot'_rot', dotp_rot'_rot']
      simp only [Real.cos_zero, Real.sin_zero]
      linear_combination dotp (a s) (a t) * h1
  have hgrow : ∀ θ, Integrable (fun g : ι ⊕ ι → ℝ => F fun x => dotp (A θ x) g)
      (stdG (ι ⊕ ι)) := by
    intro θ
    set K := ∑ s, sabs (rot' a a θ s) with hK
    have hcc : Continuous fun (g : ι ⊕ ι → ℝ) (x : S × Bool) => dotp (A θ x) g :=
      continuous_pi fun x => continuous_dotp _
    refine integrable_of_growth (hFc.comp hcc).aestronglyMeasurable (K ^ 2) fun g => ?_
    have h1 : |∑ s, sm (fun s => c s + dotp (A θ (s, false)) g) s * dotp (A θ (s, true)) g| ≤
        K * sabs g := by
      refine abs_sum_sm_mul_le _ _ fun s => (abs_dotp_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun s => sabs (rot' a a θ s)) (fun s _ => sabs_nonneg _) (Finset.mem_univ s))
        (sabs_nonneg g)
    simp only [hF]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h2.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sabs_nonneg g]
  have hsq : ∫ g, (∑ s, sm (fun s => c s + dotp (rot a a θ s) g) s * dotp (rot' a a θ s) g) ^ 2
      ∂stdG (ι ⊕ ι) ≤ L ^ 2 := by
    have h1 : ∫ g, (F fun x => dotp (A θ x) g) ∂stdG (ι ⊕ ι) =
        ∫ g, (F fun x => dotp (A 0 x) g) ∂stdG (ι ⊕ ι) :=
      integral_law_eq (A θ) (A 0) hcov hFc.measurable
    have h2 : ∀ g x y, g = Sum.elim x y → (F fun z => dotp (A 0 z) g) =
        dotp (∑ s, sm (fun s => c s + dotp (a s) x) s • a s) y ^ 2 := by
      rintro _ x y rfl
      simp only [hF, hA, ite_true, Bool.false_eq_true, ite_false, dotp_rot, dotp_rot',
        Real.cos_zero,
        Real.sin_zero, Sum.elim_inl, Sum.elim_inr, one_mul, zero_mul, add_zero, neg_zero, zero_add]
      rw [dotp_sum_smul]
    change ∫ g, (F fun x => dotp (A θ x) g) ∂stdG (ι ⊕ ι) ≤ L ^ 2
    rw [h1, integral_sum_split (hgrow 0)]
    simp only [h2 _ _ _ rfl, integral_dotp_sq]
    have h3 : ∀ x : ι → ℝ, ‖dotp (∑ s, sm (fun s => c s + dotp (a s) x) s • a s)
        (∑ s, sm (fun s => c s + dotp (a s) x) s • a s)‖ ≤ L ^ 2 := fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (dotp_self_nonneg _)]
      exact dotp_sum_smul_self_le _ (sm_nonneg _) (sum_sm _) a ha
    have h4 := norm_integral_le_of_norm_le_const (μ := stdG ι) (ae_of_all _ h3)
    simp only [probReal_univ, mul_one] at h4
    exact (le_abs_self _).trans h4
  have hint : Integrable (fun g => (∑ s, sm (fun s => c s + dotp (rot a a θ s) g) s *
      dotp (rot' a a θ s) g) ^ 2) (stdG (ι ⊕ ι)) := hgrow θ
  calc _ ≤ ∫ g, ((∑ s, sm (fun s => c s + dotp (rot a a θ s) g) s * dotp (rot' a a θ s) g) ^ 2 *
        (1 / (2 * L)) + L / 2) ∂stdG (ι ⊕ ι) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((hint.mul_const _).add (integrable_const _)) (ae_of_all _ fun g => ?_)
        dsimp only
        set z := ∑ s, sm (fun s => c s + dotp (rot a a θ s) g) s * dotp (rot' a a θ s) g
        rw [← sq_abs z, mul_one_div, div_add_div _ _ (by positivity) (by norm_num),
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|z| - L)]
    _ = (∫ g, (∑ s, sm (fun s => c s + dotp (rot a a θ s) g) s * dotp (rot' a a θ s) g) ^ 2
        ∂stdG (ι ⊕ ι)) * (1 / (2 * L)) + L / 2 := by
        rw [integral_add (hint.mul_const _) (integrable_const _), integral_mul_const]
        simp
    _ ≤ L ^ 2 * (1 / (2 * L)) + L / 2 := by
        gcongr
    _ = L := by field_simp; norm_num

/-- **Concentration.** The mean absolute deviation of the log-partition function from its
expectation is at most `1 + 2 L`. -/
private theorem concentration (c : S → ℝ) (a : S → ι → ℝ) {L : ℝ} (hL : 0 < L)
    (ha : ∀ s, dotp (a s) (a s) ≤ L ^ 2) :
    ∫ g, |(lse fun s => c s + dotp (a s) g) - ∫ g', (lse fun s => c s + dotp (a s) g') ∂stdG ι|
      ∂stdG ι ≤ 1 + 2 * L := by
  set φ : (ι → ℝ) → ℝ := fun g => lse fun s => c s + dotp (a s) g with hφ
  have hφi : Integrable φ (stdG ι) := lin_growth c a
  set P : ℝ → (ι ⊕ ι → ℝ) → ℝ := fun θ g => lse fun s => c s + dotp (rot a a θ s) g with hP
  set D : ℝ → (ι ⊕ ι → ℝ) → ℝ := fun θ g =>
    ∑ s, sm (fun s => c s + dotp (rot a a θ s) g) s * dotp (rot' a a θ s) g with hD
  have hPc : ∀ θ, Continuous (P θ) := fun θ => continuous_lse.comp (continuous_ham c _)
  have hDc : ∀ θ, Continuous (D θ) := fun θ => continuous_finsetSum _ fun s _ =>
    ((continuous_sm s).comp (continuous_ham c _)).mul (continuous_dotp _)
  have hPd : ∀ θ g, HasDerivAt (fun θ => P θ g) (D θ g) θ := fun θ g =>
    hasDerivAt_lse fun s => (hasDerivAt_dotp_rot a a θ s g).const_add (c s)
  have hPi : ∀ θ, Integrable (P θ) (stdG (ι ⊕ ι)) := fun θ => lin_growth c _
  set q : ℝ → ℝ := fun x => √(1 + x ^ 2) with hq
  have hqc : Continuous q := by fun_prop
  have hq1 : ∀ x, |x| ≤ q x := fun x => Real.abs_le_sqrt (by linarith)
  have hq2 : ∀ x, q x ≤ 1 + |x| := fun x => by
    rw [hq, Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg x, sq_abs x]
  have hq0 : ∀ x, 0 < q x := fun x => Real.sqrt_pos.2 (by positivity)
  have hqd : ∀ x, HasDerivAt q (x / q x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add 1
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    rw [mul_div_mul_left _ _ two_ne_zero]
  set A := ∑ s, (sabs (a s) + sabs (a s)) with hA
  have hDb : ∀ θ g, |D θ g| ≤ A * sabs g := fun θ g =>
    abs_sum_sm_mul_le _ _ fun s => (abs_dotp_rot'_le a a θ s g).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun s => sabs (a s) + sabs (a s))
        (fun s _ => add_nonneg (sabs_nonneg _) (sabs_nonneg _)) (Finset.mem_univ s))
        (sabs_nonneg g))
  set Θ : ℝ → ℝ := fun θ => ∫ g, q (P θ g - P 0 g) ∂stdG (ι ⊕ ι) with hΘ
  have hqi : ∀ θ, Integrable (fun g => q (P θ g - P 0 g)) (stdG (ι ⊕ ι)) := fun θ =>
    ((integrable_const (1 : ℝ)).add ((hPi θ).sub (hPi 0)).abs).mono'
      (hqc.comp ((hPc θ).sub (hPc 0))).aestronglyMeasurable (ae_of_all _ fun g => by
        rw [Real.norm_eq_abs, abs_of_pos (hq0 _)]
        exact hq2 _)
  have hder : ∀ θ, HasDerivAt Θ (∫ g, (P θ g - P 0 g) / q (P θ g - P 0 g) * D θ g
      ∂stdG (ι ⊕ ι)) θ := by
    intro θ
    have hb : ∀ x : ℝ, |x / q x| ≤ 1 := fun x => by
      rw [abs_div, abs_of_pos (hq0 x), div_le_one (hq0 x)]
      exact hq1 x
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := stdG (ι ⊕ ι))
      (F := fun θ g => q (P θ g - P 0 g))
      (F' := fun θ g => (P θ g - P 0 g) / q (P θ g - P 0 g) * D θ g)
      (bound := fun g => A * sabs g) Filter.univ_mem
      (Eventually.of_forall fun θ => (hqi θ).aestronglyMeasurable) (hqi θ) ?_
      (ae_of_all _ fun g θ _ => ?_) ?_ (ae_of_all _ fun g θ _ => ?_)).2
    · exact ((((hPc θ).sub (hPc 0)).div (hqc.comp ((hPc θ).sub (hPc 0)))
        fun g => (hq0 _).ne').mul (hDc θ)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (hDb θ g)
    · exact ((memLp_sabs (ι := ι ⊕ ι)).integrable (by norm_num)).const_mul A
    · exact (hqd _).comp θ ((hPd θ g).sub_const (P 0 g))
  have hbound : ∀ θ, ‖∫ g, (P θ g - P 0 g) / q (P θ g - P 0 g) * D θ g ∂stdG (ι ⊕ ι)‖ ≤ L := by
    intro θ
    refine (norm_integral_le_integral_norm _).trans
      (le_trans ?_ (integral_rot_deriv_le c a hL ha θ))
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_ (ae_of_all _ fun g => ?_)
    · exact ((((memLp_sabs (ι := ι ⊕ ι)).integrable (by norm_num)).const_mul A).mono'
        (hDc θ).aestronglyMeasurable (ae_of_all _ (hDb θ))).abs
    · change ‖(P θ g - P 0 g) / q (P θ g - P 0 g) * D θ g‖ ≤ |D θ g|
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hq0 _)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (hq0 _)).2 (hq1 _))
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Θ) (C := L)
    (s := Set.univ) (fun x _ => (hder x).hasDerivWithinAt) (fun x _ => hbound x) convex_univ
    (Set.mem_univ 0) (Set.mem_univ (π / 2))
  have hΘ0 : Θ 0 = 1 := by simp [hΘ, hq]
  have hΘ1 : Θ (π / 2) ≤ 1 + 2 * L := by
    rw [hΘ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < π / 2 by positivity)] at hmv
    have h1 := (le_abs_self _).trans hmv
    nlinarith [Real.pi_le_four]
  refine le_trans ?_ hΘ1
  have hφP : ∀ x y : ι → ℝ, P 0 (Sum.elim x y) = φ x ∧ P (π / 2) (Sum.elim x y) = φ y := by
    intro x y
    simp [hP, hφ, dotp_rot]
  have h1 : ∫ g, |P (π / 2) g - P 0 g| ∂stdG (ι ⊕ ι) ≤ Θ (π / 2) :=
    integral_mono ((hPi _).sub (hPi 0)).abs (hqi _) fun g => hq1 _
  refine le_trans (le_of_le_of_eq ?_ (integral_sum_split ((hPi _).sub (hPi 0)).abs).symm) h1
  simp only [Pi.sub_apply, (hφP _ _).1, (hφP _ _).2]
  have h2 : ∀ x, |φ x - ∫ y, φ y ∂stdG ι| ≤ ∫ y, |φ y - φ x| ∂stdG ι := by
    intro x
    have h3 : φ x - ∫ y, φ y ∂stdG ι = ∫ y, (φ x - φ y) ∂stdG ι := by
      rw [integral_sub (integrable_const _) hφi]
      simp
    rw [h3]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    exact integral_congr_ae (ae_of_all _ fun y => abs_sub_comm _ _)
  refine integral_mono (hφi.sub (integrable_const _)).abs ?_ h2
  have hφc : Continuous φ := continuous_lse.comp (continuous_ham c a)
  refine (((integrable_const (∫ y, |φ y| ∂stdG ι)).add hφi.abs)).mono' ?_ (ae_of_all _ fun x => ?_)
  · have h4 : StronglyMeasurable fun p : (ι → ℝ) × (ι → ℝ) => |φ p.2 - φ p.1| := by
      have : Continuous fun p : (ι → ℝ) × (ι → ℝ) => |φ p.2 - φ p.1| := by fun_prop
      exact this.stronglyMeasurable
    exact h4.integral_prod_right.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    calc ∫ y, |φ y - φ x| ∂stdG ι ≤ ∫ y, (|φ y| + |φ x|) ∂stdG ι :=
          integral_mono (hφi.sub (integrable_const _)).abs (hφi.abs.add (integrable_const _))
            fun y => abs_sub _ _
      _ = (∫ y, |φ y| ∂stdG ι) + |φ x| := by
          rw [integral_add hφi.abs (integrable_const _)]
          simp

end Concentration

/-! ### Ghirlanda–Guerra identities for Gaussian Hamiltonians on finite sets -/

section Gibbs

variable {S ι : Type*} [Fintype S] [Nonempty S] [Fintype ι] {M : ℕ}

/-- The Hamiltonian `c s + ⟨a s, g⟩`. -/
private def ham (c : S → ℝ) (a : S → ι → ℝ) (g : ι → ℝ) (s : S) : ℝ := c s + dotp (a s) g

/-- The expected log-partition function. -/
private noncomputable def fe (c : S → ℝ) (a : S → ι → ℝ) : ℝ := ∫ g, lse (ham c a g) ∂stdG ι

/-- The averaged weight of a list of replicas. -/
private noncomputable def aw (c : S → ℝ) (a : S → ι → ℝ) (σ : Fin M → S) : ℝ :=
  ∫ g, wt (ham c a g) σ ∂stdG ι

omit [Fintype S] [Nonempty S] in
private theorem cont_ham (c : S → ℝ) (a : S → ι → ℝ) : Continuous (ham c a) := continuous_ham c a

private theorem integrable_lse_ham (c : S → ℝ) (a : S → ι → ℝ) :
    Integrable (fun g => lse (ham c a g)) (stdG ι) := lin_growth c a

private theorem cont_sm_ham (c : S → ℝ) (a : S → ι → ℝ) (s : S) :
    Continuous fun g => sm (ham c a g) s := (continuous_sm s).comp (cont_ham c a)

private theorem cont_wt_ham (c : S → ℝ) (a : S → ι → ℝ) (σ : Fin M → S) :
    Continuous fun g => wt (ham c a g) σ := (continuous_wt σ).comp (cont_ham c a)

private theorem integrable_wt (c : S → ℝ) (a : S → ι → ℝ) (σ : Fin M → S) :
    Integrable (fun g => wt (ham c a g) σ) (stdG ι) :=
  (integrable_const (1 : ℝ)).mono' (cont_wt_ham c a σ).aestronglyMeasurable
    (ae_of_all _ fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg _ _)]
      exact wt_le_one _ _)

omit [Nonempty S] in
private theorem aw_nonneg (c : S → ℝ) (a : S → ι → ℝ) (σ : Fin M → S) : 0 ≤ aw c a σ :=
  integral_nonneg fun _ => wt_nonneg _ _

private theorem integral_sum_wt (c : S → ℝ) (a : S → ι → ℝ) (h : (Fin M → S) → ℝ) :
    ∫ g, ∑ σ, wt (ham c a g) σ * h σ ∂stdG ι = ∑ σ, aw c a σ * h σ := by
  rw [integral_finsetSum _ fun σ _ => (integrable_wt c a σ).mul_const _]
  exact Finset.sum_congr rfl fun σ _ => integral_mul_const _ _

private theorem sum_aw (c : S → ℝ) (a : S → ι → ℝ) : ∑ σ : Fin M → S, aw c a σ = 1 := by
  have h := integral_sum_wt (M := M) c a fun _ => 1
  simp only [mul_one, sum_wt] at h
  rw [← h]
  simp

omit [Nonempty S] in
private theorem dotp_sub_left (a b w : ι → ℝ) : dotp (a - b) w = dotp a w - dotp b w := by
  simp only [dotp, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem dotp_finsetSum_left {α : Type*} (s : Finset α) (a : α → ι → ℝ) (w : ι → ℝ) :
    dotp (∑ l ∈ s, a l) w = ∑ l ∈ s, dotp (a l) w := by
  simp only [dotp, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Integrability of a bounded continuous function times a Gaussian coordinate. -/
private theorem integrable_dotp_mul (w : ι → ℝ) {F : (ι → ℝ) → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ g, |F g| ≤ C) : Integrable (fun g => dotp w g * F g) (stdG ι) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine integrable_of_growth ((continuous_dotp w).mul hF).aestronglyMeasurable (sabs w * C)
    fun g => ?_
  rw [abs_mul, mul_right_comm]
  refine mul_le_mul ((abs_dotp_le w g).trans ?_) (hC g) (abs_nonneg _) (by
    have := sabs_nonneg w; positivity)
  exact mul_le_mul_of_nonneg_left (sabs_le_growth g) (sabs_nonneg w)

/-- Integration by parts for the weight of a list of replicas. -/
private theorem ibp_wt (c : S → ℝ) (a : S → ι → ℝ) (σ : Fin M → S) (w : ι → ℝ) :
    ∫ g, dotp w g * wt (ham c a g) σ ∂stdG ι = ∫ g, wt (ham c a g) σ *
      ∑ l, (dotp (a (σ l)) w - ∑ τ, sm (ham c a g) τ * dotp (a τ) w) ∂stdG ι := by
  set U : (ι → ℝ) → ι → ℝ := fun g => ∑ l, (a (σ l) - ∑ τ, sm (ham c a g) τ • a τ) with hU
  have hUv : ∀ g v, dotp (U g) v =
      ∑ l, (dotp (a (σ l)) v - ∑ τ, sm (ham c a g) τ * dotp (a τ) v) := by
    intro g v
    simp only [hU]
    rw [dotp_finsetSum_left]
    exact Finset.sum_congr rfl fun l _ => by rw [dotp_sub_left, dotp_sum_smul]
  have hUc : ∀ v, Continuous fun g => dotp (U g) v := fun v => by
    simp only [hUv]
    exact continuous_finsetSum _ fun l _ => continuous_const.sub
      (continuous_finsetSum _ fun τ _ => (cont_sm_ham c a τ).mul continuous_const)
  have h := ibp (F := fun g => wt (ham c a g) σ) (D := fun g v => wt (ham c a g) σ * dotp (U g) v)
    (C := 1) (cont_wt_ham c a σ).measurable
    (fun v => ((cont_wt_ham c a σ).mul (hUc v)).measurable) (fun g => ?_) (fun v => ?_)
    (fun g v => ?_) (fun g v => ?_) w
  · rw [h]
    simp only [hUv]
  · rw [abs_of_nonneg (wt_nonneg _ _)]
    exact wt_le_one _ _
  · set K := ∑ r, |dotp (a r) v| with hK
    have hKr : ∀ r, |dotp (a r) v| ≤ K := fun r =>
      Finset.single_le_sum (f := fun r => |dotp (a r) v|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ r)
    refine ⟨∑ _l : Fin M, (K + K), fun g => ?_⟩
    rw [abs_mul, abs_of_nonneg (wt_nonneg _ _)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _ _)).trans ?_
    rw [hUv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    exact (abs_sub _ _).trans (add_le_add (hKr _) (abs_sum_sm_mul_le _ _ hKr))
  · have h0 : ∀ s, HasDerivAt (fun t : ℝ => ham c a (g + t • v) s) (dotp (a s) v) 0 := fun s =>
      (hasDerivAt_dotp (a s) g v 0).const_add (c s)
    have hz : g + (0 : ℝ) • v = g := by simp
    have h1 := hasDerivAt_prod_log (Finset.univ : Finset (Fin M))
      (f := fun l t => sm (ham c a (g + t • v)) (σ l))
      (ψ := fun l => dotp (a (σ l)) v - ∑ τ, sm (ham c a (g + (0 : ℝ) • v)) τ * dotp (a τ) v)
      (t := 0) fun l _ => hasDerivAt_sm h0 (σ l)
    simp only [hz] at h1
    rw [hUv]
    exact h1
  · rw [dotp_eq_sum_single (U g) v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Replica averages do not see a coordinate that a function ignores. -/
private theorem sum_wt_new [DecidableEq (Fin M)] (H : S → ℝ) {n : ℕ} {p l : Fin M} (hp : p.1 < n)
    (hl : n ≤ l.1) {f : (Fin M → S) → ℝ}
    (hf : ∀ σ τ (i : Fin M), n ≤ i.1 → f (Function.update σ i τ) = f σ) (C : S → S → ℝ) :
    ∑ σ, wt H σ * (f σ * C (σ l) (σ p)) =
      ∑ σ, wt H σ * (f σ * ∑ τ, sm H τ * C τ (σ p)) := by
  rw [sum_wt_resample H l]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have h1 : p ≠ l := fun h => by rw [h] at hp; omega
  rw [hf σ τ l hl, Function.update_self, Function.update_of_ne h1]
  ring

/-- Integration by parts for a replica average. -/
private theorem ibp_replicas (c : S → ℝ) (a v : S → ι → ℝ) {lam : ℝ} {C : S → S → ℝ}
    (hav : ∀ s t, dotp (a s) (v t) = lam * C s t) {n : ℕ} {p q : Fin M} (hp : p.1 < n)
    (hq : q.1 = n) {f : (Fin M → S) → ℝ}
    (hf : ∀ σ τ (i : Fin M), n ≤ i.1 → f (Function.update σ i τ) = f σ) :
    ∫ g, ∑ σ : Fin M → S, wt (ham c a g) σ * (f σ * dotp (v (σ p)) g) ∂stdG ι =
      lam * (∑ l ∈ Finset.univ.filter (fun l : Fin M => l.1 < n),
        ∑ σ, aw c a σ * (f σ * C (σ l) (σ p)) - n * ∑ σ, aw c a σ * (f σ * C (σ q) (σ p))) := by
  classical
  have hcs : ∀ s, Continuous fun g => sm (ham c a g) s := cont_sm_ham c a
  have hiD : ∀ σ : Fin M → S, Integrable (fun g => f σ * (dotp (v (σ p)) g * wt (ham c a g) σ))
      (stdG ι) := fun σ => (integrable_dotp_mul (C := 1) _ (cont_wt_ham c a σ) fun g => by
    rw [abs_of_nonneg (wt_nonneg _ _)]; exact wt_le_one _ _).const_mul _
  have h1 : ∫ g, ∑ σ : Fin M → S, wt (ham c a g) σ * (f σ * dotp (v (σ p)) g) ∂stdG ι =
      ∑ σ : Fin M → S, f σ * ∫ g, wt (ham c a g) σ *
        ∑ l, (dotp (a (σ l)) (v (σ p)) - ∑ τ, sm (ham c a g) τ * dotp (a τ) (v (σ p))) ∂stdG ι := by
    simp_rw [← ibp_wt c a _ (v _), ← integral_const_mul]
    rw [← integral_finsetSum _ fun σ _ => hiD σ]
    refine integral_congr_ae (ae_of_all _ fun g => Finset.sum_congr rfl fun σ _ => ?_)
    ring
  have hiE : ∀ σ : Fin M → S, Integrable (fun g => f σ * (wt (ham c a g) σ *
      ∑ l, (dotp (a (σ l)) (v (σ p)) - ∑ τ,
        sm (ham c a g) τ * dotp (a τ) (v (σ p))))) (stdG ι) := by
    intro σ
    set K := ∑ r, |dotp (a r) (v (σ p))| with hK
    have hKr : ∀ r, |dotp (a r) (v (σ p))| ≤ K := fun r =>
      Finset.single_le_sum (f := fun r => |dotp (a r) (v (σ p))|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ r)
    refine Integrable.const_mul ?_ _
    refine (integrable_const (∑ _l : Fin M, (K + K))).mono' ?_ (ae_of_all _ fun g => ?_)
    · exact ((cont_wt_ham c a σ).mul (continuous_finsetSum _ fun l _ => continuous_const.sub
        (continuous_finsetSum _ fun τ _ => (hcs τ).mul continuous_const))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg _ _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (wt_le_one _ _)).trans ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      exact (abs_sub _ _).trans (add_le_add (hKr _) (abs_sum_sm_mul_le _ _ hKr))
  rw [h1]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun σ _ => hiE σ]
  -- the pointwise identity
  have h2 : ∀ g, ∑ σ : Fin M → S, f σ * (wt (ham c a g) σ *
      ∑ l, (dotp (a (σ l)) (v (σ p)) - ∑ τ, sm (ham c a g) τ * dotp (a τ) (v (σ p)))) =
      lam * (∑ l ∈ Finset.univ.filter (fun l : Fin M => l.1 < n),
        ∑ σ, wt (ham c a g) σ * (f σ * C (σ l) (σ p)) -
          n * ∑ σ, wt (ham c a g) σ * (f σ * C (σ q) (σ p))) := by
    intro g
    set H := ham c a g with hH
    set X := ∑ σ : Fin M → S, wt H σ * (f σ * ∑ τ, sm H τ * C τ (σ p)) with hX
    have h3 : ∀ l : Fin M, n ≤ l.1 → ∑ σ, wt H σ * (f σ * C (σ l) (σ p)) = X :=
      fun l hl => sum_wt_new H hp hl hf C
    have h4 : ∑ σ : Fin M → S, f σ * (wt H σ *
        ∑ l, (dotp (a (σ l)) (v (σ p)) - ∑ τ, sm H τ * dotp (a τ) (v (σ p)))) =
        lam * (∑ l, ∑ σ : Fin M → S, wt H σ * (f σ * C (σ l) (σ p)) - M * X) := by
      rw [Finset.sum_comm, hX, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [hav]
      have h5 : ∑ τ, sm H τ * (lam * C τ (σ p)) = lam * ∑ τ, sm H τ * C τ (σ p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [h5, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [h4, h3 q hq.ge]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin M => l.1 < n)]
    have h6 : ∑ l ∈ Finset.univ.filter (fun l : Fin M => ¬ l.1 < n),
        ∑ σ, wt H σ * (f σ * C (σ l) (σ p)) = ((M : ℝ) - n) * X := by
      rw [Finset.sum_congr rfl fun l hl => h3 l (not_lt.1 (Finset.mem_filter.1 hl).2),
        Finset.sum_const, nsmul_eq_mul]
      congr 1
      have h7 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (fun l : Fin M => l.1 < n)
      have h8 : (Finset.univ.filter (fun l : Fin M => l.1 < n)).card = n := by
        have h9 : Finset.univ.filter (fun l : Fin M => l.1 < n) = Finset.Iio q := by
          ext l
          simp [Fin.lt_def, hq]
        rw [h9, Fin.card_Iio, hq]
      rw [h8, Finset.card_univ, Fintype.card_fin] at h7
      have h10 : (n : ℝ) + ((Finset.univ.filter (fun l : Fin M => ¬ l.1 < n)).card : ℝ) = M := by
        exact_mod_cast h7
      linarith
    rw [h6]
    ring
  simp_rw [h2]
  rw [integral_const_mul, integral_sub, integral_finsetSum, integral_const_mul]
  · simp_rw [integral_sum_wt]
  · exact fun l _ => integrable_finsetSum _ fun σ _ => (integrable_wt c a σ).mul_const _
  · exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun σ _ =>
      (integrable_wt c a σ).mul_const _
  · exact (integrable_finsetSum _ fun σ _ => (integrable_wt c a σ).mul_const _).const_mul _

/-- The disorder-averaged Gibbs mean of the field `v`. -/
private noncomputable def gmean (c : S → ℝ) (a v : S → ι → ℝ) : ℝ :=
  ∫ g, ∑ s, sm (ham c a g) s * dotp (v s) g ∂stdG ι

/-- The disorder-averaged Gibbs mean absolute deviation of `v` from `gmean c a v`. -/
private noncomputable def gdev (c : S → ℝ) (a v : S → ι → ℝ) : ℝ :=
  ∫ g, ∑ s, sm (ham c a g) s * |dotp (v s) g - gmean c a v| ∂stdG ι

private theorem integrable_sm_dotp (c : S → ℝ) (a v : S → ι → ℝ) :
    Integrable (fun g => ∑ s, sm (ham c a g) s * dotp (v s) g) (stdG ι) := by
  refine integrable_finsetSum _ fun s _ => ?_
  simp_rw [mul_comm (sm _ s)]
  refine integrable_dotp_mul (C := 1) _ (cont_sm_ham c a s) fun g => ?_
  rw [abs_of_nonneg (sm_nonneg _ _)]
  exact sm_le_one _ _

private theorem integrable_sm_dev (c : S → ℝ) (a v : S → ι → ℝ) (m : ℝ) :
    Integrable (fun g => ∑ s, sm (ham c a g) s * |dotp (v s) g - m|) (stdG ι) := by
  refine integrable_finsetSum _ fun s _ => ?_
  refine ((integrable_dotp (v s)).sub (integrable_const m)).abs.mono'
    ((cont_sm_ham c a s).mul ((continuous_dotp _).sub continuous_const).abs).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sm_nonneg _ _), abs_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (sm_le_one _ _)

/-- **Ghirlanda–Guerra identities, finite form.** -/
private theorem gg_finite (c : S → ℝ) (a v : S → ι → ℝ) {lam : ℝ} {C : S → S → ℝ}
    (hav : ∀ s t, dotp (a s) (v t) = lam * C s t) (hC : ∀ s, C s s = 1) {n : ℕ} {p q z o : Fin M}
    (hp : p.1 < n) (hq : q.1 = n) (hz : z.1 = 0) (ho : o.1 = 1) {f : (Fin M → S) → ℝ}
    (hf : ∀ σ τ (i : Fin M), n ≤ i.1 → f (Function.update σ i τ) = f σ) (hf1 : ∀ σ, |f σ| ≤ 1) :
    |lam * (∑ l ∈ (Finset.univ.filter (fun l : Fin M => l.1 < n)).erase p,
        ∑ σ, aw c a σ * (f σ * C (σ l) (σ p)) +
        (∑ σ, aw c a σ * f σ) * (∑ σ : Fin M → S, aw c a σ * C (σ o) (σ z)) -
          n * ∑ σ, aw c a σ * (f σ * C (σ q) (σ p)))| ≤ gdev c a v := by
  set m := gmean c a v with hm
  have h1 := ibp_replicas c a v hav hp hq hf
  have h2 : m = lam * (1 - ∑ σ : Fin M → S, aw c a σ * C (σ o) (σ z)) := by
    have h3 := ibp_replicas (M := M) c a v hav (n := 1) (p := z) (q := o) (by omega) ho
      (f := fun _ => 1) (fun _ _ _ _ => rfl)
    have h4 : Finset.univ.filter (fun l : Fin M => l.1 < 1) = {z} := by
      ext l
      simp [Fin.ext_iff, hz]
    simp only [h4, Finset.sum_singleton, one_mul, hC, mul_one, Nat.cast_one, sum_aw] at h3
    rw [← h3, hm, gmean]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    exact (sum_wt_marginal (ham c a g) z fun s => dotp (v s) g).symm
  have h5 : ∑ l ∈ Finset.univ.filter (fun l : Fin M => l.1 < n),
      ∑ σ, aw c a σ * (f σ * C (σ l) (σ p)) = ∑ σ, aw c a σ * f σ +
        ∑ l ∈ (Finset.univ.filter (fun l : Fin M => l.1 < n)).erase p,
          ∑ σ, aw c a σ * (f σ * C (σ l) (σ p)) := by
    rw [← Finset.add_sum_erase _ _ (show p ∈ Finset.univ.filter (fun l : Fin M => l.1 < n) by
      simp [hp])]
    simp only [hC, mul_one]
  have hint1 : Integrable (fun g => ∑ σ : Fin M → S, wt (ham c a g) σ * (f σ * dotp (v (σ p)) g))
      (stdG ι) := by
    refine integrable_finsetSum _ fun σ _ => ?_
    have := (integrable_dotp_mul (C := 1) (v (σ p)) (cont_wt_ham c a σ) fun g => by
      rw [abs_of_nonneg (wt_nonneg _ _)]; exact wt_le_one _ _).const_mul (f σ)
    refine this.congr (ae_of_all _ fun g => ?_)
    change f σ * (dotp (v (σ p)) g * wt (ham c a g) σ) = _
    ring
  have hint2 : Integrable (fun g => ∑ σ : Fin M → S, wt (ham c a g) σ * f σ) (stdG ι) :=
    integrable_finsetSum _ fun σ _ => (integrable_wt c a σ).mul_const _
  have h6 : lam * (∑ l ∈ (Finset.univ.filter (fun l : Fin M => l.1 < n)).erase p,
        ∑ σ, aw c a σ * (f σ * C (σ l) (σ p)) +
        (∑ σ, aw c a σ * f σ) * (∑ σ : Fin M → S, aw c a σ * C (σ o) (σ z)) -
          n * ∑ σ, aw c a σ * (f σ * C (σ q) (σ p))) =
      ∫ g, ((∑ σ : Fin M → S, wt (ham c a g) σ * (f σ * dotp (v (σ p)) g)) -
        (∑ σ : Fin M → S, wt (ham c a g) σ * f σ) * m) ∂stdG ι := by
    rw [integral_sub hint1 (hint2.mul_const _), h1, integral_mul_const, integral_sum_wt, h2, h5]
    ring
  rw [h6, gdev]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (hint1.sub (hint2.mul_const _)).abs (integrable_sm_dev c a v m) fun g => ?_)
  dsimp only
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← sum_wt_marginal (ham c a g) p fun s => |dotp (v s) g - m|]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have h7 : wt (ham c a g) σ * (f σ * dotp (v (σ p)) g) - wt (ham c a g) σ * f σ * m =
      wt (ham c a g) σ * (f σ * (dotp (v (σ p)) g - m)) := by ring
  rw [h7, abs_mul, abs_of_nonneg (wt_nonneg _ _), abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hf1 σ)) (wt_nonneg _ _)

/-! ### Fluctuations and second differences -/

private theorem lse_add_const (h : S → ℝ) (x : ℝ) : lse (fun s => h s + x) = lse h + x := by
  unfold lse
  simp only [Real.exp_add]
  rw [← Finset.sum_mul, Real.log_mul (sum_exp_pos h).ne' (Real.exp_pos x).ne', Real.log_exp]

omit [Fintype S] [Nonempty S] in
private theorem ham_add_smul (c : S → ℝ) (a v : S → ι → ℝ) (t : ℝ) (g : ι → ℝ) (s : S) :
    ham c (fun s => a s + t • v s) g s = ham c a g s + t * dotp (v s) g := by
  unfold ham
  rw [dotp_comm (a s + t • v s), dotp_add_smul, dotp_comm g, dotp_comm g]
  ring

/-- The gradient inequality for the expected log-partition function. -/
private theorem fe_ge (c : S → ℝ) (a v : S → ι → ℝ) (t : ℝ) :
    fe c a + t * gmean c a v ≤ fe c fun s => a s + t • v s := by
  unfold fe gmean
  rw [← integral_const_mul, ← integral_add (integrable_lse_ham c a)
    ((integrable_sm_dotp c a v).const_mul t)]
  refine integral_mono ((integrable_lse_ham c a).add ((integrable_sm_dotp c a v).const_mul t))
    (integrable_lse_ham c _) fun g => ?_
  refine le_trans (le_of_eq ?_) (lse_ge (ham c (fun s => a s + t • v s) g) (ham c a g))
  dsimp only
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [ham_add_smul]; ring

/-- The increment of the expected log-partition function is controlled by the mean of the field
and a second difference. -/
private theorem fe_sub_le (c : S → ℝ) (a v : S → ι → ℝ) {t τ : ℝ} (ht : 0 < t) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ t) : (fe c fun s => a s + τ • v s) - fe c a ≤ τ * (gmean c a v +
      ((fe c fun s => a s + t • v s) + (fe c fun s => a s + (-t) • v s) - 2 * fe c a) / t) := by
  have h1 := fe_ge c a v (-t)
  have h2 : ∀ x : ℝ, (fun s => (a s + τ • v s) + (x - τ) • v s) = fun s => a s + x • v s := by
    intro x
    ext s i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 := fe_ge c (fun s => a s + τ • v s) v (t - τ)
  have h4 := fe_ge c (fun s => a s + τ • v s) v (0 - τ)
  rw [h2] at h3 h4
  have h5 : (fun s => a s + (0 : ℝ) • v s) = a := by ext s i; simp
  rw [h5] at h4
  set F := fe c fun s => a s + τ • v s
  set Fp := fe c fun s => a s + t • v s
  set Fm := fe c fun s => a s + (-t) • v s
  set G := gmean c (fun s => a s + τ • v s) v
  have h6 : t * F ≤ τ * Fp + (t - τ) * fe c a := by nlinarith
  have h7 : t * (F - fe c a) ≤ t * (τ * (gmean c a v + (Fp + Fm - 2 * fe c a) / t)) := by
    have h8 : t * (τ * (gmean c a v + (Fp + Fm - 2 * fe c a) / t)) =
        τ * (t * gmean c a v + (Fp + Fm - 2 * fe c a)) := by field_simp
    rw [h8]
    nlinarith
  exact le_of_mul_le_mul_left h7 ht

private theorem lse_abs_le (w z : S → ℝ) : lse (fun s => w s + |z s|) ≤
    Real.log 2 + max (lse fun s => w s + z s) (lse fun s => w s - z s) := by
  set m := max (lse fun s => w s + z s) (lse fun s => w s - z s) with hm
  have h1 : ∑ s, Real.exp (w s + |z s|) ≤ 2 * Real.exp m := by
    have h2 : ∑ s, Real.exp (w s + z s) ≤ Real.exp m := by
      rw [← Real.log_le_iff_le_exp (sum_exp_pos _)]
      exact le_max_left _ _
    have h3 : ∑ s, Real.exp (w s - z s) ≤ Real.exp m := by
      rw [← Real.log_le_iff_le_exp (sum_exp_pos _)]
      exact le_max_right _ _
    refine le_trans ?_ (by linarith : (∑ s, Real.exp (w s + z s)) + ∑ s, Real.exp (w s - z s) ≤ _)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rcases abs_cases (z s) with h | h <;> rw [h.1]
    · linarith [Real.exp_pos (w s - z s)]
    · rw [← sub_eq_add_neg]
      linarith [Real.exp_pos (w s + z s)]
  unfold lse
  refine (Real.log_le_log (sum_exp_pos _) h1).trans (le_of_eq ?_)
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]

/-- **Fluctuation bound.** The mean deviation of the field `v` is controlled by a second
difference of the expected log-partition function and its fluctuations. -/
private theorem gdev_le (c : S → ℝ) (a v : S → ι → ℝ) {t L : ℝ} (ht : 0 < t) (hL : 0 < L)
    (h0 : ∀ s, dotp (a s) (a s) ≤ L ^ 2)
    (hp : ∀ s, dotp (a s + t • v s) (a s + t • v s) ≤ L ^ 2)
    (hm : ∀ s, dotp (a s + (-t) • v s) (a s + (-t) • v s) ≤ L ^ 2) :
    gdev c a v ≤ (Real.log 2 + ((fe c fun s => a s + t • v s) +
      (fe c fun s => a s + (-t) • v s) - 2 * fe c a) + 3 * (1 + 2 * L)) / t := by
  set m := gmean c a v with hmdef
  set Fp := fe c fun s => a s + t • v s with hFp
  set Fm := fe c fun s => a s + (-t) • v s with hFm
  set F := fe c a with hF
  have hgp : F + t * m ≤ Fp := fe_ge c a v t
  have hgm : F + -t * m ≤ Fm := fe_ge c a v (-t)
  set dev : (S → ι → ℝ) → (ι → ℝ) → ℝ := fun b g => |lse (ham c b g) - fe c b| with hdev
  have hdevi : ∀ b, Integrable (dev b) (stdG ι) := fun b =>
    ((integrable_lse_ham c b).sub (integrable_const _)).abs
  have c0 : ∫ g, dev a g ∂stdG ι ≤ 1 + 2 * L := concentration c a hL h0
  have cp : ∫ g, dev (fun s => a s + t • v s) g ∂stdG ι ≤ 1 + 2 * L := concentration c _ hL hp
  have cm : ∫ g, dev (fun s => a s + (-t) • v s) g ∂stdG ι ≤ 1 + 2 * L := concentration c _ hL hm
  rw [le_div_iff₀ ht, gdev, mul_comm, ← integral_const_mul]
  have hpt : ∀ g, t * ∑ s, sm (ham c a g) s * |dotp (v s) g - m| ≤
      (Real.log 2 + (Fp + Fm - 2 * F)) + (dev a g + dev (fun s => a s + t • v s) g +
        dev (fun s => a s + (-t) • v s) g) := by
    intro g
    have h1 := lse_ge (fun s => ham c a g s + |t * (dotp (v s) g - m)|) (ham c a g)
    have h2 := lse_abs_le (ham c a g) fun s => t * (dotp (v s) g - m)
    have h3 : (lse fun s => ham c a g s + t * (dotp (v s) g - m)) =
        lse (ham c (fun s => a s + t • v s) g) - t * m := by
      have : (fun s => ham c a g s + t * (dotp (v s) g - m)) =
          fun s => ham c (fun s => a s + t • v s) g s + -(t * m) := by
        ext s; rw [ham_add_smul]; ring
      rw [this, lse_add_const]
      ring
    have h4 : (lse fun s => ham c a g s - t * (dotp (v s) g - m)) =
        lse (ham c (fun s => a s + (-t) • v s) g) + t * m := by
      have : (fun s => ham c a g s - t * (dotp (v s) g - m)) =
          fun s => ham c (fun s => a s + (-t) • v s) g s + t * m := by
        ext s; rw [ham_add_smul]; ring
      rw [this, lse_add_const]
    have h5 : t * ∑ s, sm (ham c a g) s * |dotp (v s) g - m| =
        ∑ s, sm (ham c a g) s * (ham c a g s + |t * (dotp (v s) g - m)| - ham c a g s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [abs_mul, abs_of_pos ht]
      ring
    rw [h3, h4] at h2
    rw [h5]
    have d0 := neg_abs_le (lse (ham c a g) - fe c a)
    have dp := le_abs_self (lse (ham c (fun s => a s + t • v s) g) - Fp)
    have dm := le_abs_self (lse (ham c (fun s => a s + (-t) • v s) g) - Fm)
    have np : 0 ≤ dev (fun s => a s + t • v s) g := abs_nonneg _
    have nm : 0 ≤ dev (fun s => a s + (-t) • v s) g := abs_nonneg _
    have h6 : max (lse (ham c (fun s => a s + t • v s) g) - t * m)
        (lse (ham c (fun s => a s + (-t) • v s) g) + t * m) ≤ (Fp + Fm - F) +
        (dev (fun s => a s + t • v s) g + dev (fun s => a s + (-t) • v s) g) := by
      refine max_le ?_ ?_
      · change _ ≤ (Fp + Fm - F) + (|_ - Fp| + _)
        linarith
      · change _ ≤ (Fp + Fm - F) + (_ + |_ - Fm|)
        linarith
    change _ ≤ _ + (|_ - F| + _ + _)
    linarith
  have hint := ((hdevi a).add (hdevi fun s => a s + t • v s)).add (hdevi fun s => a s + (-t) • v s)
  refine (integral_mono ((integrable_sm_dev c a v m).const_mul t)
    ((integrable_const _).add hint) hpt).trans ?_
  rw [integral_add' (integrable_const _) hint, integral_add' ((hdevi a).add (hdevi _)) (hdevi _),
    integral_add' (hdevi a) (hdevi _)]
  simp only [integral_const, probReal_univ, one_smul]
  linarith

end Gibbs

/-! ### The cavity functional of a covariance matrix -/

section LogCosh

private theorem log_cosh_nonneg (y : ℝ) : 0 ≤ Real.log (Real.cosh y) :=
  Real.log_nonneg (Real.one_le_cosh y)

private theorem log_cosh_le_abs (y : ℝ) : Real.log (Real.cosh y) ≤ |y| := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos y), Real.cosh_eq]
  have h1 := Real.exp_le_exp.2 (le_abs_self y)
  have h2 := Real.exp_le_exp.2 (neg_le_abs y)
  linarith

private theorem continuous_log_cosh : Continuous fun y : ℝ => Real.log (Real.cosh y) :=
  Real.continuous_cosh.log fun y => (Real.cosh_pos y).ne'

private theorem hasDerivAt_log_cosh (h x : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (h + x)))
    (Real.sinh (h + x) / Real.cosh (h + x)) x := by
  have h1 : HasDerivAt (fun x => h + x) 1 x := (hasDerivAt_id x).const_add h
  have h2 := (Real.hasDerivAt_cosh (h + x)).comp x h1
  simpa using h2.log (Real.cosh_pos _).ne'

private theorem hasDerivAt_sinh_div_cosh (h x : ℝ) :
    HasDerivAt (fun x => Real.sinh (h + x) / Real.cosh (h + x)) (1 / Real.cosh (h + x) ^ 2) x := by
  have h1 : HasDerivAt (fun x => h + x) 1 x := (hasDerivAt_id x).const_add h
  have h2 := (Real.hasDerivAt_cosh (h + x)).comp x h1
  have h3 := (Real.hasDerivAt_sinh (h + x)).comp x h1
  refine (h3.div h2 (Real.cosh_pos _).ne').congr_deriv ?_
  simp only [Function.comp_apply, mul_one]
  congr 1
  have := Real.cosh_sq (h + x)
  nlinarith

private theorem abs_sinh_div_cosh_le (x : ℝ) : |Real.sinh x / Real.cosh x| ≤ 1 := by
  rw [abs_div, abs_of_pos (Real.cosh_pos x), div_le_one (Real.cosh_pos x), abs_le]
  have h1 := Real.sinh_lt_cosh x
  have h2 := Real.sinh_lt_cosh (-x)
  rw [Real.sinh_neg, Real.cosh_neg] at h2
  constructor <;> linarith

private theorem abs_one_div_cosh_sq_le (x : ℝ) : |1 / Real.cosh x ^ 2| ≤ 1 := by
  have h1 := Real.one_le_cosh x
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  nlinarith

end LogCosh

/-- The mean logarithm of the average of `cosh (h + z)` over a finite Gaussian family. -/
private noncomputable def lamG (h : ℝ) {S ι : Type*} [Fintype S] [Fintype ι] (a : S → ι → ℝ) : ℝ :=
  (∫ g, (lse fun s => Real.log (Real.cosh (h + dotp (a s) g))) ∂stdG ι) -
    Real.log (Fintype.card S)

section Lam

variable {S ι κ : Type*} [Fintype S] [Nonempty S] [Fintype ι] [Fintype κ] {h : ℝ}

private theorem abs_lamG_sub_le (h : ℝ) (a : S → ι → ℝ) (b : S → κ → ℝ) {δ : ℝ}
    (hδ : ∀ s t, |dotp (a s) (a t) - dotp (b s) (b t)| ≤ δ) : |lamG h a - lamG h b| ≤ 3 * δ := by
  have h1 := comparison (F := fun _ x => Real.log (Real.cosh (h + x)))
    (F' := fun _ x => Real.sinh (h + x) / Real.cosh (h + x))
    (F'' := fun _ x => 1 / Real.cosh (h + x) ^ 2) (fun _ x => hasDerivAt_log_cosh h x)
    (fun _ x => hasDerivAt_sinh_div_cosh h x)
    (fun _ => continuous_const.div₀ ((Real.continuous_cosh.comp (continuous_const.add
      continuous_id)).pow 2) fun x => (pow_pos (Real.cosh_pos _) 2).ne')
    (fun _ x => abs_sinh_div_cosh_le _) (fun _ x => abs_one_div_cosh_sq_le _) a b hδ
  unfold lamG
  rwa [sub_sub_sub_cancel_right]

private theorem lamG_congr (h : ℝ) (a : S → ι → ℝ) (b : S → κ → ℝ)
    (hab : ∀ s t, dotp (a s) (a t) = dotp (b s) (b t)) : lamG h a = lamG h b := by
  have := abs_lamG_sub_le h a b (δ := 0) fun s t => by rw [hab, sub_self, abs_zero]
  rw [mul_zero] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

private theorem lamG_eq (h : ℝ) (a : S → ι → ℝ) : lamG h a =
    ∫ g, Real.log ((∑ s, Real.cosh (h + dotp (a s) g)) / Fintype.card S) ∂stdG ι := by
  have hc : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have h1 := integrable_lse (F := fun (_ : S) x => Real.log (Real.cosh (h + x)))
    (fun _ => continuous_log_cosh.comp (continuous_const.add continuous_id)) (fun _ x => by
      have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
        (f := fun x => Real.log (Real.cosh (h + x)))
        (f' := fun x => Real.sinh (h + x) / Real.cosh (h + x)) (s := Set.univ) (x := 0) (y := x)
        (fun x _ => (hasDerivAt_log_cosh h x).hasDerivWithinAt)
        (fun x _ => abs_sinh_div_cosh_le _) convex_univ (Set.mem_univ _) (Set.mem_univ _)
      simpa using h2) a
  have h2 : ∀ g, Real.log ((∑ s, Real.cosh (h + dotp (a s) g)) / Fintype.card S) =
      (lse fun s => Real.log (Real.cosh (h + dotp (a s) g))) - Real.log (Fintype.card S) := by
    intro g
    have h3 : 0 < ∑ s, Real.cosh (h + dotp (a s) g) :=
      Finset.sum_pos (fun s _ => Real.cosh_pos _) Finset.univ_nonempty
    rw [Real.log_div h3.ne' hc.ne', lse]
    congr 2
    exact Finset.sum_congr rfl fun s _ => (Real.exp_log (Real.cosh_pos _)).symm
  simp only [h2]
  rw [integral_sub h1 (integrable_const _)]
  simp [lamG]

end Lam

/-! ### The cavity functional as a function of the covariance matrix -/

open scoped MatrixOrder ComplexOrder in
/-- A positive semidefinite matrix is the Gram matrix (pairwise dot products) of a finite family
of vectors. -/
private theorem exists_gram {M : ℕ} (C : Fin M → Fin M → ℝ) (hs : ∀ i j, C i j = C j i)
    (hp : ∀ c : Fin M → ℝ, 0 ≤ ∑ i, ∑ j, c i * c j * C i j) :
    ∃ a : Fin M → Fin M → ℝ, ∀ i j, dotp (a i) (a j) = C i j := by
  have h1 : (Matrix.of C).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      simp [hs i j]
    · refine (hp x).trans_eq ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h1.nonneg
  refine ⟨fun i r => B r i, fun i j => ?_⟩
  have h2 := congrFun (congrFun hB i) j
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, Matrix.of_apply] at h2
  exact h2.symm

private theorem exists_gram_dotp {M : ℕ} {ι : Type*} [Fintype ι] (a : Fin M → ι → ℝ) :
    ∃ b : Fin M → Fin M → ℝ, ∀ i j, dotp (b i) (b j) = dotp (a i) (a j) := by
  refine exists_gram (fun i j => dotp (a i) (a j)) (fun i j => dotp_comm _ _) fun c => ?_
  have h1 : ∑ i, ∑ j, c i * c j * dotp (a i) (a j) = dotp (∑ i, c i • a i) (∑ i, c i • a i) := by
    rw [dotp_sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotp_comm, dotp_sum_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [dotp_comm (a j)]; ring
  rw [h1]
  exact dotp_self_nonneg _

/-- The cavity functional extends to a continuous function of the covariance matrix. -/
private theorem exists_lam (h : ℝ) {M : ℕ} (hM : 0 < M) : ∃ Λ : (Fin M → Fin M → ℝ) → ℝ,
    Continuous Λ ∧ ∀ (ι : Type) [Fintype ι] (a : Fin M → ι → ℝ),
      Λ (fun i j => dotp (a i) (a j)) = lamG h a := by
  classical
  have instLocalAuto1 : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  set G : Set (Fin M → Fin M → ℝ) :=
    {C | ∃ a : Fin M → Fin M → ℝ, ∀ i j, dotp (a i) (a j) = C i j} with hG
  set l : (Fin M → Fin M → ℝ) → ℝ := fun C =>
    if H : ∃ a : Fin M → Fin M → ℝ, ∀ i j, dotp (a i) (a j) = C i j then lamG h H.choose
    else 0 with hl
  have h1 : ∀ (ι : Type) [Fintype ι] (a : Fin M → ι → ℝ),
      l (fun i j => dotp (a i) (a j)) = lamG h a := by
    intro ι _ a
    have H := exists_gram_dotp a
    rw [hl]
    simp only [H, dite_true]
    exact lamG_congr h _ _ H.choose_spec
  have h2 : LipschitzOnWith 3 l G := by
    refine LipschitzOnWith.of_dist_le_mul fun C hC C' hC' => ?_
    obtain ⟨a, ha⟩ := hC
    obtain ⟨a', ha'⟩ := hC'
    have e : C = fun i j => dotp (a i) (a j) := by funext i j; exact (ha i j).symm
    have e' : C' = fun i j => dotp (a' i) (a' j) := by funext i j; exact (ha' i j).symm
    rw [e, e', h1, h1, Real.dist_eq, ← e, ← e']
    refine abs_lamG_sub_le h a a' fun i j => ?_
    rw [ha, ha', ← Real.dist_eq]
    exact (dist_le_pi_dist (C i) (C' i) j).trans (dist_le_pi_dist C C' i)
  obtain ⟨Λ, hΛ, he⟩ := h2.extend_real
  refine ⟨Λ, hΛ.continuous, fun ι _ a => ?_⟩
  obtain ⟨b, hb⟩ := exists_gram_dotp a
  rw [← he ⟨b, hb⟩, h1]

/-- The continuous extension of the cavity functional. -/
private noncomputable def lamM (h : ℝ) (M : ℕ) (C : Fin (M + 1) → Fin (M + 1) → ℝ) : ℝ :=
  (exists_lam h (Nat.succ_pos M)).choose C

private theorem continuous_lamM (h : ℝ) (M : ℕ) : Continuous (lamM h M) :=
  (exists_lam h (Nat.succ_pos M)).choose_spec.1

private theorem lamM_eq (h : ℝ) (M : ℕ) {ι : Type} [Fintype ι] (a : Fin (M + 1) → ι → ℝ)
    {C : Fin (M + 1) → Fin (M + 1) → ℝ} (hC : ∀ i j, dotp (a i) (a j) = C i j) :
    lamM h M C = lamG h a := by
  have h1 : C = fun i j => dotp (a i) (a j) := by funext i j; exact (hC i j).symm
  rw [h1]
  exact (exists_lam h (Nat.succ_pos M)).choose_spec.2 ι a

/-! ### A uniqueness lemma for a hierarchy of differential equations -/

private theorem hierarchy_step {d : ℕ → ℕ → ℝ → ℝ} {B C a : ℝ}
    (hder : ∀ M n, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (d M n) (-((n : ℝ) + 1) * d M (n + 1) s) s)
    (hbd : ∀ M n, ∀ s ∈ Set.Icc (0 : ℝ) 1, |d M n s| ≤ C * B ^ n) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h0 : ∀ n, Tendsto (fun M => d M n a) atTop (𝓝 0)) (m : ℕ) :
    ∀ n, ∀ ε > 0, ∀ᶠ M in atTop, ∀ s ∈ Set.Icc a 1,
      |d M n s| ≤ ε + C * B ^ (n + m) * ((n + m).choose m : ℝ) * (s - a) ^ m := by
  induction m with
  | zero =>
    intro n ε hε
    refine Eventually.of_forall fun M s hs => ?_
    have := hbd M n s ⟨ha.1.trans hs.1, hs.2⟩
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero]
    linarith
  | succ m ih =>
    intro n ε hε
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    filter_upwards [ih (n + 1) (ε / (2 * ((n : ℝ) + 1))) (by positivity),
      (h0 n).eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with M hM hM0 s hs
    have hM0' : |d M n a| ≤ ε / 2 := by
      have : |d M n a| < ε / 2 := by simpa using hM0
      exact this.le
    set c : ℝ := C * B ^ (n + (m + 1)) * ((n + (m + 1)).choose (m + 1) : ℝ) with hc
    have hsub : ∀ x ∈ Set.Icc a s, x ∈ Set.Icc (0 : ℝ) 1 := fun x hx =>
      ⟨ha.1.trans hx.1, hx.2.trans hs.2⟩
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := d M n)
      (f' := fun x => -((n : ℝ) + 1) * d M (n + 1) x) (a := a) (b := s)
      (B := fun x => ε / 2 + ε / 2 * (x - a) + c * (x - a) ^ (m + 1))
      (B' := fun x => ε / 2 + c * (((m + 1 : ℕ) : ℝ) * (x - a) ^ m))
      (fun x hx => (hder M n x (hsub x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hder M n x (hsub x (Set.Ico_subset_Icc_self hx))).hasDerivWithinAt)
      (by simpa using hM0') (fun x => ?_) (fun x hx => ?_) (Set.right_mem_Icc.2 hs.1)
    · rw [Real.norm_eq_abs] at key
      have h1 : s - a ≤ 1 := by linarith [ha.1, hs.2]
      nlinarith
    · have h1 : HasDerivAt (fun x : ℝ => x - a) 1 x := (hasDerivAt_id x).sub_const a
      have h2 := ((h1.const_mul (ε / 2)).const_add (ε / 2)).add ((h1.pow (m + 1)).const_mul c)
      refine h2.congr_deriv ?_
      simp
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hn]
      have h1 := hM x ⟨hx.1, (hx.2.le).trans hs.2⟩
      have h2 : (((n + 1 + m).choose m : ℕ) : ℝ) * ((n : ℝ) + 1) =
          ((n + (m + 1)).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        have h3 := Nat.choose_succ_right_eq (n + 1 + m) m
        have h4 : n + 1 + m - m = n + 1 := by omega
        have h5 : n + (m + 1) = n + 1 + m := by omega
        rw [h4] at h3
        rw [h5]
        exact_mod_cast h3.symm
      calc ((n : ℝ) + 1) * |d M (n + 1) x| ≤ ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1)) +
            C * B ^ (n + 1 + m) * ((n + 1 + m).choose m : ℝ) * (x - a) ^ m) :=
            mul_le_mul_of_nonneg_left h1 hn.le
        _ = ε / 2 + C * B ^ (n + 1 + m) * ((((n + 1 + m).choose m : ℕ) : ℝ) * ((n : ℝ) + 1)) *
            (x - a) ^ m := by field_simp
        _ = _ := by
          rw [h2, hc, show n + 1 + m = n + (m + 1) by omega]
          ring

private theorem hierarchy_interval {d : ℕ → ℕ → ℝ → ℝ} {B C a : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hder : ∀ M n, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (d M n) (-((n : ℝ) + 1) * d M (n + 1) s) s)
    (hbd : ∀ M n, ∀ s ∈ Set.Icc (0 : ℝ) 1, |d M n s| ≤ C * B ^ n) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h0 : ∀ n, Tendsto (fun M => d M n a) atTop (𝓝 0)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ s ∈ Set.Icc a 1, s ≤ a + 1 / (4 * B) → |d M n s| ≤ ε := by
  have hlim : Tendsto (fun m : ℕ => C * (2 * B) ^ n * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (C * (2 * B) ^ n)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [hierarchy_step hder hbd ha h0 m n (ε / 2) (half_pos hε)] with M hM s hs hsa
  refine (hM s hs).trans ?_
  have h1 : 0 ≤ s - a := sub_nonneg.2 hs.1
  have h2 : (s - a) ^ m ≤ (1 / (4 * B)) ^ m := pow_le_pow_left₀ h1 (by linarith) m
  have h3 : ((n + m).choose m : ℝ) ≤ 2 ^ (n + m) := by
    exact_mod_cast Nat.choose_le_two_pow (n + m) m
  have h4 : C * B ^ (n + m) * ((n + m).choose m : ℝ) * (s - a) ^ m ≤
      C * B ^ (n + m) * 2 ^ (n + m) * (1 / (4 * B)) ^ m := by
    have h5 : 0 ≤ C * B ^ (n + m) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 h5) h2 (pow_nonneg h1 _) (by positivity)
  have h5 : C * B ^ (n + m) * 2 ^ (n + m) * (1 / (4 * B)) ^ m =
      C * (2 * B) ^ n * (1 / 2 : ℝ) ^ m := by
    have h6 : (B * 2 * (1 / (4 * B))) = 1 / 2 := by field_simp; norm_num
    calc _ = C * (2 * B) ^ n * (B * 2 * (1 / (4 * B))) ^ m := by
          rw [mul_pow, mul_pow, mul_pow, pow_add, pow_add]; ring
      _ = _ := by rw [h6]
  linarith

/-- **Uniqueness for the hierarchy `dₙ' = -(n + 1) dₙ₊₁`.** If the initial values tend to `0` and
the functions satisfy geometric bounds, then they tend to `0` uniformly on `[0, 1]`. -/
private theorem hierarchy {d : ℕ → ℕ → ℝ → ℝ} {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C)
    (hder : ∀ M n, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (d M n) (-((n : ℝ) + 1) * d M (n + 1) s) s)
    (hbd : ∀ M n, ∀ s ∈ Set.Icc (0 : ℝ) 1, |d M n s| ≤ C * B ^ n)
    (h0 : ∀ n, Tendsto (fun M => d M n 0) atTop (𝓝 0)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1, |d M n s| ≤ ε := by
  have key : ∀ i : ℕ, ∀ n, ∀ ε > 0, ∀ᶠ M in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      s ≤ i * (1 / (4 * B)) → |d M n s| ≤ ε := by
    intro i
    induction i with
    | zero =>
      intro n ε hε
      filter_upwards [(h0 n).eventually (Metric.ball_mem_nhds 0 hε)] with M hM s hs hs0
      have h1 : s = 0 := le_antisymm (by simpa using hs0) hs.1
      have h2 : |d M n 0| < ε := by simpa using hM
      rw [h1]
      exact h2.le
    | succ i ih =>
      intro n ε hε
      by_cases h1 : (i : ℝ) * (1 / (4 * B)) ≤ 1
      · have ha : (i : ℝ) * (1 / (4 * B)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, h1⟩
        have h2 : ∀ n, Tendsto (fun M => d M n ((i : ℝ) * (1 / (4 * B)))) atTop (𝓝 0) := by
          intro n
          rw [Metric.tendsto_nhds]
          intro η hη
          filter_upwards [ih n (η / 2) (half_pos hη)] with M hM
          rw [Real.dist_eq, sub_zero]
          linarith [hM _ ha le_rfl]
        filter_upwards [ih n ε hε, hierarchy_interval hB hC hder hbd ha h2 n hε]
          with M h3 h4 s hs h5
        by_cases h6 : s ≤ (i : ℝ) * (1 / (4 * B))
        · exact h3 s hs h6
        · refine h4 s ⟨(not_le.1 h6).le, hs.2⟩ (h5.trans (le_of_eq ?_))
          push_cast
          ring
      · filter_upwards [ih n ε hε] with M h3 s hs _
        exact h3 s hs (hs.2.trans (not_le.1 h1).le)
  obtain ⟨i, hi⟩ := exists_nat_gt (4 * B)
  filter_upwards [key i n ε hε] with M hM s hs
  refine hM s hs (hs.2.trans ?_)
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  linarith

/-! ### Overlap arrays with the Ghirlanda–Guerra identities -/

/-- Infinite arrays with entries in `[-1, 1]`. -/
private abbrev Arr : Type := ℕ → ℕ → Set.Icc (-1 : ℝ) 1

/-- Relabelling of an array. -/
private def Arr.perm (ρ : ℕ → ℕ) (R : Arr) : Arr := fun i j => R (ρ i) (ρ j)

private theorem measurable_perm (ρ : ℕ → ℕ) : Measurable (Arr.perm ρ) := by
  unfold Arr.perm
  fun_prop

private theorem measurable_entry (i j : ℕ) : Measurable fun R : Arr => (R i j : ℝ) := by
  fun_prop

/-- A function of an array that depends only on the entries with both indices below `n`. -/
private def DepOn (n : ℕ) (f : Arr → ℝ) : Prop :=
  ∀ R R' : Arr, (∀ i < n, ∀ j < n, R i j = R' i j) → f R = f R'

/-- The indicator function with real values. -/
private noncomputable def ind (A : Set ℝ) (x : ℝ) : ℝ := A.indicator (fun _ => 1) x

private theorem ind_of_mem {A : Set ℝ} {x : ℝ} (h : x ∈ A) : ind A x = 1 := by simp [ind, h]

private theorem ind_of_notMem {A : Set ℝ} {x : ℝ} (h : x ∉ A) : ind A x = 0 := by simp [ind, h]

private theorem ind_nonneg (A : Set ℝ) (x : ℝ) : 0 ≤ ind A x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) x

private theorem ind_le_one (A : Set ℝ) (x : ℝ) : ind A x ≤ 1 := by
  by_cases h : x ∈ A
  · rw [ind_of_mem h]
  · rw [ind_of_notMem h]; exact zero_le_one

private theorem measurable_ind {A : Set ℝ} (hA : MeasurableSet A) : Measurable (ind A) :=
  measurable_const.indicator hA

/-- The law of an exchangeable positive semidefinite overlap array that satisfies the
Ghirlanda–Guerra identities. -/
private structure GGArray (μ : Measure Arr) : Prop where
  symm : ∀ᵐ R ∂μ, ∀ i j, (R i j : ℝ) = R j i
  diag : ∀ᵐ R ∂μ, ∀ i, (R i i : ℝ) = 1
  psd : ∀ᵐ R ∂μ, ∀ (n : ℕ) (c : ℕ → ℝ),
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i * c j * (R i j : ℝ)
  exch : ∀ ρ : ℕ → ℕ, Function.Injective ρ → MeasurePreserving (Arr.perm ρ) μ μ
  gg : ∀ n p, p < n → ∀ f : Arr → ℝ, Measurable f → (∃ C, ∀ R, |f R| ≤ C) → DepOn n f →
    ∀ A : Set ℝ, MeasurableSet A → (n : ℝ) * ∫ R, f R * ind A (R p n) ∂μ =
      (∫ R, f R ∂μ) * μ.real {R | (R 0 1 : ℝ) ∈ A} +
        ∑ l ∈ (Finset.range n).erase p, ∫ R, f R * ind A (R p l) ∂μ

/-- The parameters given by the law of an overlap. -/
private noncomputable def mpar (μ : Measure Arr) (k i : ℕ) : ℝ :=
  μ.real {R | (R 0 1 : ℝ) ∈ Set.Iio ((i : ℝ) / k)}

section Patterns

variable {μ : Measure Arr}

/-- The Ghirlanda–Guerra identities for events. -/
private theorem GGArray.gg_set [IsProbabilityMeasure μ] (h : GGArray μ) {n p : ℕ} (hp : p < n)
    {E : Set Arr} (hE : MeasurableSet E)
    (hdep : ∀ R R' : Arr, (∀ i < n, ∀ j < n, R i j = R' i j) → R ∈ E → R' ∈ E)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (n : ℝ) * μ.real (E ∩ {R | (R p n : ℝ) ∈ A}) = μ.real E * μ.real {R | (R 0 1 : ℝ) ∈ A} +
      ∑ l ∈ (Finset.range n).erase p, μ.real (E ∩ {R | (R p l : ℝ) ∈ A}) := by
  have hm : ∀ l, MeasurableSet {R : Arr | (R p l : ℝ) ∈ A} := fun l => measurable_entry p l hA
  have h1 : ∀ l, ∫ R, E.indicator (fun _ => (1 : ℝ)) R * ind A (R p l) ∂μ =
      μ.real (E ∩ {R | (R p l : ℝ) ∈ A}) := by
    intro l
    rw [← integral_indicator_one (hE.inter (hm l))]
    refine integral_congr_ae (ae_of_all _ fun R => ?_)
    by_cases h1 : R ∈ E <;> by_cases h2 : (R p l : ℝ) ∈ A <;> simp [ind, h1, h2]
  have h2 := h.gg n p hp (E.indicator fun _ => 1) (measurable_const.indicator hE)
    ⟨1, fun R => by by_cases h1 : R ∈ E <;> simp [h1]⟩ (fun R R' hR => by
      have h3 : R ∈ E ↔ R' ∈ E := ⟨hdep R R' hR, hdep R' R fun i hi j hj => (hR i hi j hj).symm⟩
      by_cases h1 : R ∈ E
      · simp [h1, h3.1 h1]
      · simp [h1, mt h3.2 h1]) A hA
  simp only [h1] at h2
  rw [h2]
  congr 2
  exact integral_indicator_one hE

/-- A finite injective list of indices extends to an injection of `ℕ`. -/
private theorem exists_injective_extend {m : ℕ} (v : Fin m → ℕ) (hv : Function.Injective v) :
    ∃ ρ : ℕ → ℕ, Function.Injective ρ ∧ ∀ i : Fin m, ρ i = v i := by
  have hle : ∀ i, v i ≤ ∑ j, v j := fun i =>
    Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨fun k => if h : k < m then v ⟨k, h⟩ else (∑ j, v j) + 1 + k, fun a b hab => ?_,
    fun i => by simp⟩
  by_cases ha : a < m <;> by_cases hb : b < m
  · simp only [ha, hb, dite_eq_left] at hab
    simpa using hv hab
  · simp only [ha, hb, dite_eq_left, dite_eq_right, not_false_eq_true] at hab
    have := hle ⟨a, ha⟩
    omega
  · simp only [ha, hb, dite_eq_left, dite_eq_right, not_false_eq_true] at hab
    have := hle ⟨b, hb⟩
    omega
  · simp only [ha, hb, dite_eq_right, not_false_eq_true] at hab
    omega

private theorem GGArray.ae_perm (h : GGArray μ) {ρ : ℕ → ℕ} (hπ : Function.Injective ρ)
    {P : Arr → Prop} (hP : ∀ᵐ R ∂μ, P R) : ∀ᵐ R ∂μ, P (Arr.perm ρ R) :=
  (h.exch ρ hπ).quasiMeasurePreserving.ae hP

private theorem GGArray.real_perm (h : GGArray μ) {ρ : ℕ → ℕ} (hπ : Function.Injective ρ)
    {E : Set Arr} (hE : MeasurableSet E) : μ.real (Arr.perm ρ ⁻¹' E) = μ.real E := by
  rw [measureReal_def, measureReal_def, (h.exch ρ hπ).measure_preimage hE.nullMeasurableSet]

/-- The event that all overlaps of the first `n` points lie in sets prescribed by labels. -/
private def pat {L : Type*} (I : L → L → Set ℝ) (lab : ℕ → L) (n : ℕ) : Set Arr :=
  {R | ∀ i < n, ∀ j < n, i ≠ j → (R i j : ℝ) ∈ I (lab i) (lab j)}

private theorem measurableSet_pat {L : Type*} {I : L → L → Set ℝ}
    (hI : ∀ a b, MeasurableSet (I a b)) (lab : ℕ → L) (n : ℕ) : MeasurableSet (pat I lab n) := by
  have : pat I lab n = ⋂ i, ⋂ (_ : i < n), ⋂ j, ⋂ (_ : j < n), ⋂ (_ : i ≠ j),
      {R : Arr | (R i j : ℝ) ∈ I (lab i) (lab j)} := by
    ext R
    simp [pat]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => measurable_entry i j (hI _ _)

/-- **Positivity of the overlaps** (Talagrand's positivity principle for exact identities). -/
private theorem GGArray.nonneg [IsProbabilityMeasure μ] (h : GGArray μ) :
    ∀ᵐ R ∂μ, ∀ i j, 0 ≤ (R i j : ℝ) := by
  have key : ∀ ε > 0, μ.real {R | (R 0 1 : ℝ) ∈ Set.Iio (-ε)} = 0 := by
    intro ε hε
    set a := μ.real {R | (R 0 1 : ℝ) ∈ Set.Iio (-ε)} with ha
    set E : ℕ → Set Arr := pat (L := Unit) (fun _ _ => Set.Iio (-ε)) (fun _ => ()) with hE
    have hEm : ∀ n, MeasurableSet (E n) := fun n =>
      measurableSet_pat (fun _ _ => measurableSet_Iio) _ n
    have ha0 : 0 ≤ a := measureReal_nonneg
    have hstep : ∀ n, 1 ≤ n → a * μ.real (E n) ≤ μ.real (E (n + 1)) := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : ∀ p < n, (n : ℝ) * μ.real (E n ∩ {R | (R p n : ℝ) ∈ Set.Ici (-ε)}) =
          μ.real (E n) * (1 - a) := by
        intro p hp
        rw [h.gg_set hp (hEm n) (fun R R' hR hRE i hi j hj hij => by
          rw [← hR i hi j hj]; exact hRE i hi j hj hij) measurableSet_Ici]
        have h2 : ∑ l ∈ (Finset.range n).erase p,
            μ.real (E n ∩ {R | (R p l : ℝ) ∈ Set.Ici (-ε)}) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have h3 : E n ∩ {R | (R p l : ℝ) ∈ Set.Ici (-ε)} = ∅ := by
            ext R
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_empty_iff_false,
              iff_false, not_and, not_le]
            intro hR
            exact hR p hp l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))
              (Finset.ne_of_mem_erase hl).symm
          rw [h3]
          simp
        rw [h2, add_zero]
        congr 1
        have h4 : {R : Arr | (R 0 1 : ℝ) ∈ Set.Ici (-ε)} =
            {R : Arr | (R 0 1 : ℝ) ∈ Set.Iio (-ε)}ᶜ := by
          ext R
          simp
        have h5 : MeasurableSet {R : Arr | (R 0 1 : ℝ) ∈ Set.Iio (-ε)} :=
          measurable_entry 0 1 measurableSet_Iio
        rw [h4, probReal_compl_eq_one_sub h5]
      have h5 : μ.real (E n) ≤ μ.real (E (n + 1)) +
          ∑ p ∈ Finset.range n, μ.real (E n ∩ {R | (R p n : ℝ) ∈ Set.Ici (-ε)}) := by
        have h6 : μ.real (E n) ≤ μ.real (E (n + 1) ∪
            ⋃ p ∈ Finset.range n, E n ∩ {R | (R p n : ℝ) ∈ Set.Ici (-ε)}) := by
          rw [measureReal_def, measureReal_def]
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
          filter_upwards [h.symm] with R hs hR
          by_cases h7 : ∀ p < n, (R p n : ℝ) < -ε
          · left
            intro i hi j hj hij
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi <;>
              rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
            · exact hR i hi j hj hij
            · subst hj; exact h7 i hi
            · subst hi
              change (R i j : ℝ) < -ε
              rw [hs]
              exact h7 j hj
            · exact absurd (hi.trans hj.symm) hij
          · right
            push Not at h7
            obtain ⟨p, hp, hp'⟩ := h7
            exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hp)) ⟨hR, hp'⟩
        exact h6.trans ((measureReal_union_le _ _).trans
          (add_le_add le_rfl (measureReal_biUnion_finset_le _ _)))
      have h8 : ∑ p ∈ Finset.range n, μ.real (E n ∩ {R | (R p n : ℝ) ∈ Set.Ici (-ε)}) =
          μ.real (E n) * (1 - a) := by
        have h9 : ∀ p ∈ Finset.range n, μ.real (E n ∩ {R | (R p n : ℝ) ∈ Set.Ici (-ε)}) =
            μ.real (E n) * (1 - a) / n := fun p hp => by
          rw [eq_div_iff hn0.ne', mul_comm]
          exact h1 p (Finset.mem_range.1 hp)
        rw [Finset.sum_congr rfl h9, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [h8] at h5
      linarith
    have hpow : ∀ n, a ^ n ≤ μ.real (E (n + 1)) := by
      intro n
      induction n with
      | zero =>
        have h1 : E (0 + 1) = Set.univ := by
          ext R
          simp only [hE, pat, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          intro i hi j hj hij
          omega
        rw [h1]
        simp
      | succ n ih =>
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ih ha0).trans (hstep (n + 1) (by omega))
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hzero : μ.real (E (n + 1)) = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
      left
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [h.psd, h.diag] with R hp hd hR
      have h1 := hp (n + 1) fun _ => 1
      have h2 : ∀ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (1 : ℝ) * 1 * (R i j : ℝ) ≤
          1 - n * ε := by
        intro i hi
        rw [← Finset.add_sum_erase _ _ hi, hd i]
        have h3 : ∑ j ∈ (Finset.range (n + 1)).erase i, (1 : ℝ) * 1 * (R i j : ℝ) ≤
            ∑ j ∈ (Finset.range (n + 1)).erase i, (-ε) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h4 : (R i j : ℝ) < -ε := hR i (Finset.mem_range.1 hi) j
            (Finset.mem_range.1 (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm
          linarith
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range, nsmul_eq_mul] at h3
        simp only [Nat.add_sub_cancel] at h3
        linarith
      have h5 := h1.trans (Finset.sum_le_sum h2)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h5
      have h6 : 1 < n * ε := by rwa [div_lt_iff₀ hε] at hn
      have h7 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have h1 := hpow n
    rw [hzero] at h1
    exact eq_zero_of_pow_eq_zero (le_antisymm h1 (pow_nonneg ha0 n))
  have h01 : ∀ᵐ R ∂μ, 0 ≤ (R 0 1 : ℝ) := by
    have h1 : ∀ n : ℕ, ∀ᵐ R ∂μ, -(1 / ((n : ℝ) + 1)) ≤ (R 0 1 : ℝ) := by
      intro n
      have h2 := key (1 / ((n : ℝ) + 1)) (by positivity)
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h2
      rw [measure_eq_zero_iff_ae_notMem] at h2
      filter_upwards [h2] with R hR
      simpa using hR
    filter_upwards [ae_all_iff.2 h1] with R hR
    have h3 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).neg
    exact le_of_tendsto h3 (Eventually.of_forall hR)
  have hij : ∀ i j, i ≠ j → ∀ᵐ R ∂μ, 0 ≤ (R i j : ℝ) := by
    intro i j hij
    obtain ⟨ρ, hπ, hπ'⟩ := exists_injective_extend ![i, j] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all)
    filter_upwards [h.ae_perm hπ h01] with R hR
    have h0 := hπ' 0
    have h1 := hπ' 1
    simp only [Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simpa [Arr.perm, h0, h1] using hR
  filter_upwards [h.diag, ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    (Classical.em (i = j)).elim (fun e => (ae_of_all μ fun R (hne : i ≠ j) => absurd e hne :
      ∀ᵐ R ∂μ, i ≠ j → 0 ≤ (R i j :
        ℝ))) fun e => (hij i j e).mono fun R hR _ => hR] with R hd hR i j
  by_cases e : i = j
  · subst e; rw [hd]; exact zero_le_one
  · exact hR i j e

end Patterns

section Duplication

variable {μ : Measure Arr}

/-- **Duplication.** If a pattern of overlaps has positive probability and the overlaps of the
point `p` with the other points are below `u`, then so has the pattern with a copy of `p`
added whose overlap with `p` is below `u`. -/
private theorem GGArray.duplicate [IsProbabilityMeasure μ] (h : GGArray μ) {L : Type*}
    {I : L → L → Set ℝ} (hI : ∀ a b, MeasurableSet (I a b)) (hsym : ∀ a b, I a b = I b a)
    {lab : ℕ → L} {n p : ℕ} (hn : 2 ≤ n) (hp : p < n) (hlab : lab n = lab p) {u : ℝ}
    (hu : ∀ b, I (lab p) b ⊆ Set.Iio u) (hpp : I (lab p) (lab p) = Set.Iio u)
    (hpos : 0 < μ.real (pat I lab n)) : 0 < μ.real (pat I lab (n + 1)) := by
  classical
  by_contra hcon
  have hzero : μ.real (pat I lab (n + 1)) = 0 := le_antisymm (not_lt.1 hcon) measureReal_nonneg
  have hEm : ∀ n, MeasurableSet (pat I lab n) := measurableSet_pat hI lab
  -- the candidates
  set q : ℕ → ℕ := fun j => if j = 0 then p else n + j - 1 with hq
  have hqinj : Function.Injective q := by
    intro a b hab
    simp only [hq] at hab
    split_ifs at hab <;> omega
  have hqp : ∀ j, q j = p ∨ n ≤ q j := fun j => by
    simp only [hq]
    split_ifs with h0
    · exact Or.inl rfl
    · right; omega
  set sw : ℕ → ℕ → ℕ := fun j => ⇑(Equiv.swap p (q j)) with hsw
  have hswinj : ∀ j, Function.Injective (sw j) := fun j => (Equiv.swap p (q j)).injective
  have hswp : ∀ j, sw j p = q j := fun j => Equiv.swap_apply_left _ _
  have hswo : ∀ j k, k < n → k ≠ p → sw j k = k := fun j k hk hkp => by
    refine Equiv.swap_apply_of_ne_of_ne hkp ?_
    rcases hqp j with h1 | h1
    · rw [h1]; exact hkp
    · omega
  -- two good candidates have overlap at least `u`
  have hgood : ∀ᵐ R ∂μ, ∀ i j, i ≠ j → Arr.perm (sw i) R ∈ pat I lab n →
      Arr.perm (sw j) R ∈ pat I lab n → u ≤ (R (q i) (q j) : ℝ) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun R hne => absurd hij hne
    set ρ : ℕ → ℕ := fun k => if k < n then sw i k else if k = n then q j else
      k + n + q i + q j with hπ
    have hsm : ∀ k < n, sw i k < n ∨ (k = p ∧ sw i k = q i) := fun k hk => by
      by_cases hkp : k = p
      · right; exact ⟨hkp, by rw [hkp]; exact hswp i⟩
      · left; rw [hswo i k hk hkp]; exact hk
    have hne1 : ∀ k < n, sw i k ≠ q j := by
      intro k hk he
      by_cases hkp : k = p
      · rw [hkp, hswp] at he; exact hij (hqinj he)
      · rw [hswo i k hk hkp] at he
        rcases hqp j with h1 | h1
        · exact hkp (he.trans h1)
        · omega
    have hπinj : Function.Injective ρ := by
      intro a b hab
      simp only [hπ] at hab
      by_cases ha : a < n <;> by_cases hb : b < n
      · rw [ite_eq_left ha, ite_eq_left hb] at hab; exact hswinj i hab
      · rw [ite_eq_left ha, ite_eq_right hb] at hab
        by_cases hb' : b = n
        · rw [ite_eq_left hb'] at hab; exact absurd hab (hne1 a ha)
        · rw [ite_eq_right hb'] at hab
          rcases hsm a ha with h1 | h1 <;> omega
      · rw [ite_eq_right ha, ite_eq_left hb] at hab
        by_cases ha' : a = n
        · rw [ite_eq_left ha'] at hab; exact absurd hab.symm (hne1 b hb)
        · rw [ite_eq_right ha'] at hab
          rcases hsm b hb with h1 | h1 <;> omega
      · rw [ite_eq_right ha, ite_eq_right hb] at hab
        by_cases ha' : a = n <;> by_cases hb' : b = n
        · omega
        · rw [ite_eq_left ha', ite_eq_right hb'] at hab; omega
        · rw [ite_eq_right ha', ite_eq_left hb'] at hab; omega
        · rw [ite_eq_right ha', ite_eq_right hb'] at hab; omega
    have hnull : ∀ᵐ R ∂μ, R ∉ pat I lab (n + 1) := by
      rw [← measure_eq_zero_iff_ae_notMem]
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at hzero
      exact hzero
    filter_upwards [h.ae_perm hπinj hnull, h.symm] with R hR hs _ hi hj
    by_contra hlt
    rw [not_le] at hlt
    apply hR
    have hπn : ρ n = q j := by simp [hπ]
    have hπk : ∀ k < n, ρ k = sw i k := fun k hk => by simp [hπ, hk]
    have hnew : ∀ k < n, (R (sw i k) (q j) : ℝ) ∈ I (lab k) (lab n) := by
      intro k hk
      rw [hlab]
      by_cases hkp : k = p
      · rw [hkp, hswp, hpp]; exact hlt
      · have h1 := hj k hk p hp hkp
        simp only [Arr.perm, hswp, hswo j k hk hkp] at h1
        rw [hswo i k hk hkp]
        exact h1
    intro a ha b hb hab
    simp only [Arr.perm]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
    · rw [hπk a ha, hπk b hb]; exact hi a ha b hb hab
    · subst hb; rw [hπn, hπk a ha]; exact hnew a ha
    · subst ha; rw [hπn, hπk b hb, hs, hsym]; exact hnew b hb
    · exact absurd (ha.trans hb.symm) hab
  -- the probability of avoiding `[u, 1]`
  set γ := μ.real {R | (R 0 1 : ℝ) ∈ Set.Ici u} with hγ
  set F : ℕ → Set Arr := fun j => pat I lab n ∩ {R | ∀ i < j, (R p (n + i) : ℝ) < u} with hF
  have hFm : ∀ j, MeasurableSet (F j) := by
    intro j
    refine (hEm n).inter ?_
    have : {R : Arr | ∀ i < j, (R p (n + i) : ℝ) < u} =
        ⋂ i, ⋂ (_ : i < j), {R : Arr | (R p (n + i) : ℝ) < u} := by ext R; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_entry _ _) measurable_const
  have hFs : ∀ j, ((n : ℝ) + j - 1) * μ.real (F j) ≤ ((n : ℝ) + j) * μ.real (F (j + 1)) := by
    intro j
    have h1 := h.gg_set (n := n + j) (p := p) (by omega) (hFm j) (fun R R' hR hRE => by
      refine ⟨fun i hi k hk hik => ?_, fun i hi => ?_⟩
      · rw [← hR i (by omega) k (by omega)]; exact hRE.1 i hi k hk hik
      · rw [← hR p (by omega) (n + i) (by omega)]; exact hRE.2 i hi) (measurableSet_Ici (a := u))
    have h2 : ∑ l ∈ (Finset.range (n + j)).erase p,
        μ.real (F j ∩ {R | (R p l : ℝ) ∈ Set.Ici u}) = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hlp := Finset.ne_of_mem_erase hl
      have hln := Finset.mem_range.1 (Finset.mem_of_mem_erase hl)
      have h3 : F j ∩ {R | (R p l : ℝ) ∈ Set.Ici u} = ∅ := by
        ext R
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_empty_iff_false,
          iff_false, not_and, not_le]
        intro hR
        by_cases hl' : l < n
        · exact hu _ (hR.1 p hp l hl' hlp.symm)
        · have := hR.2 (l - n) (by omega)
          rwa [show n + (l - n) = l by omega] at this
      rw [h3]
      simp
    rw [h2, add_zero] at h1
    have h4 : μ.real (F j) = μ.real (F (j + 1)) +
        μ.real (F j ∩ {R | (R p (n + j) : ℝ) ∈ Set.Ici u}) := by
      rw [← measureReal_sdiff_add_inter (s := F j)
        (measurable_entry p (n + j) (measurableSet_Ici (a := u)))]
      congr 2
      ext R
      simp only [hF, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_Ici, not_le]
      constructor
      · rintro ⟨⟨h5, h6⟩, h7⟩
        refine ⟨h5, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact h6 i hi
        · subst hi; exact h7
      · rintro ⟨h5, h6⟩
        exact ⟨⟨h5, fun i hi => h6 i (by omega)⟩, h6 j (by omega)⟩
    have h5 : γ ≤ 1 := measureReal_le_one
    have h6 : 0 ≤ μ.real (F j) := measureReal_nonneg
    push_cast at h1
    nlinarith
  have hF0 : μ.real (F 0) = μ.real (pat I lab n) := by
    congr 1
    ext R
    simp [hF]
  set e := μ.real (pat I lab n) with he
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hFlow : ∀ j : ℕ, e / n * (1 / ((j : ℝ) + 1)) ≤ μ.real (F j) := by
    have h1 : ∀ j : ℕ, e * ((n : ℝ) - 1) ≤ ((n : ℝ) + j - 1) * μ.real (F j) := by
      intro j
      induction j with
      | zero => rw [hF0]; push_cast; linarith
      | succ j ih =>
        have h2 := ih.trans (hFs j)
        push_cast
        linarith
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h2 : 0 < (n : ℝ) + j - 1 := by linarith
    have h3 : e / ((n : ℝ) + j - 1) ≤ μ.real (F j) := by
      rw [div_le_iff₀ h2]
      nlinarith [h1 j]
    refine le_trans ?_ h3
    rw [div_mul_div_comm, mul_one]
    refine div_le_div_of_nonneg_left hpos.le h2 ?_
    nlinarith
  -- disjoint events
  set Q : ℕ → Set Arr := fun j => Arr.perm (sw j) ⁻¹' pat I lab n with hQ
  have hQm : ∀ j, MeasurableSet (Q j) := fun j => measurable_perm _ (hEm n)
  have hdis : ∀ j, μ.real (F j) ≤ μ.real (disjointed Q j) := by
    intro j
    rw [← h.real_perm (hswinj j) (hFm j), measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hgood, h.symm] with R hR hs hRF
    rw [disjointed_apply, Set.mem_sdiff]
    refine ⟨hRF.1, ?_⟩
    simp only [Finset.sup_set_eq_biUnion, Set.mem_iUnion, not_exists]
    intro i hi hRi
    have hij : i < j := by simpa using hi
    have h1 := hR i j hij.ne hRi hRF.1
    have h2 : (R (q j) (q i) : ℝ) < u := by
      by_cases hi0 : i = 0
      · have h3 := hRF.2 (j - 1) (by omega)
        simp only [Arr.perm, hswp] at h3
        have h4 : sw j (n + (j - 1)) = p := by
          have h5 : q j = n + (j - 1) := by simp only [hq]; rw [ite_eq_right (by omega)]; omega
          rw [← h5]
          exact Equiv.swap_apply_right _ _
        rw [h4] at h3
        simpa [hq, hi0] using h3
      · have h3 := hRF.2 (i - 1) (by omega)
        simp only [Arr.perm, hswp] at h3
        have h5 : q i = n + (i - 1) := by simp only [hq]; rw [ite_eq_right hi0]; omega
        have h4 : sw j (n + (i - 1)) = q i := by
          rw [← h5]
          refine Equiv.swap_apply_of_ne_of_ne ?_ (fun h6 => hij.ne (hqinj h6))
          rw [h5]; omega
        rwa [h4] at h3
    rw [hs] at h2
    linarith
  have hsum : ∀ J : ℕ, e / n * ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) ≤ 1 := by
    intro J
    rw [Finset.mul_sum]
    calc _ ≤ ∑ j ∈ Finset.range J, μ.real (disjointed Q j) :=
          Finset.sum_le_sum fun j _ => (hFlow j).trans (hdis j)
      _ = μ.real (⋃ j ∈ Finset.range J, disjointed Q j) := by
          rw [measureReal_biUnion_finset]
          · exact fun a _ b _ hab => disjoint_disjointed Q hab
          · exact fun j _ => MeasurableSet.disjointed hQm j
      _ ≤ 1 := measureReal_le_one
  have hdiv := Tendsto.const_mul_atTop (show 0 < e / n by positivity)
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨J, hJ⟩ := (hdiv.eventually (eventually_gt_atTop 1)).exists
  exact absurd (hsum J) (not_le.2 hJ)

end Duplication

section Ultrametric

variable {μ : Measure Arr}

/-- The pattern of a point `0` and copies of two points `1` and `2`. -/
private def triPat (t δ c u : ℝ) : Fin 3 → Fin 3 → Set ℝ :=
  ![![Set.univ, Set.Iio t, Set.Ico (t + δ) u], ![Set.Iio t, Set.Iio u, Set.Ico c u],
    ![Set.Ico (t + δ) u, Set.Ico c u, Set.Iio u]]

/-- The labels `0, 1, 2, 1, 2, …`. -/
private def triLab (i : ℕ) : Fin 3 := if i = 0 then 0 else if i % 2 = 1 then 1 else 2

/-- A pattern with two groups of close points that a third point separates is impossible. -/
private theorem GGArray.triPat_null [IsProbabilityMeasure μ] (h : GGArray μ) {t δ c u : ℝ}
    (hδ : 0 < δ) (htu : t + δ < u) (hcu : u ≤ c + δ ^ 2 / 8) (_hu : u ≤ 2) (hc : -1 ≤ c) :
    μ.real (pat (triPat t δ c u) triLab 3) = 0 := by
  by_contra hne
  have hpos : 0 < μ.real (pat (triPat t δ c u) triLab 3) :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  have hm : ∀ a b, MeasurableSet (triPat t δ c u a b) := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      first
      | exact MeasurableSet.univ
      | exact measurableSet_Iio
      | exact measurableSet_Ico
  have hsym : ∀ a b, triPat t δ c u a b = triPat t δ c u b a := by
    intro a b
    fin_cases a <;> fin_cases b <;> rfl
  have hall : ∀ n, 3 ≤ n → 0 < μ.real (pat (triPat t δ c u) triLab n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hpos
    | succ n hn ih =>
      by_cases hpar : n % 2 = 1
      · have h1 : triLab n = 1 := by simp [triLab, hpar, show n ≠ 0 by omega]
        have h2 : triLab 1 = 1 := by simp [triLab]
        refine h.duplicate hm hsym (p := 1) (by omega) (by omega) (h1.trans h2.symm)
          (u := u) ?_ ?_ ih
        · intro b
          rw [h2]
          fin_cases b
          · exact Set.Iio_subset_Iio (by linarith)
          · exact subset_rfl
          · exact fun x hx => hx.2
        · rw [h2]; rfl
      · have h1 : triLab n = 2 := by simp [triLab, hpar, show n ≠ 0 by omega]
        have h2 : triLab 2 = 2 := by simp [triLab]
        refine h.duplicate hm hsym (p := 2) (by omega) (by omega) (h1.trans h2.symm)
          (u := u) ?_ ?_ ih
        · intro b
          rw [h2]
          fin_cases b
          · exact fun x hx => hx.2
          · exact fun x hx => hx.2
          · exact subset_rfl
        · rw [h2]; rfl
  obtain ⟨m, hm8⟩ := exists_nat_gt (8 / δ ^ 2)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 8 / δ ^ 2).trans hm8
  have hmne : m ≠ 0 := by
    rintro rfl
    simp at hm0
  have hP := hall (1 + 2 * m) (by omega)
  -- the test vector
  have hbad : ∀ᵐ R ∂μ, R ∉ pat (triPat t δ c u) triLab (1 + 2 * m) := by
    filter_upwards [h.psd, h.diag, h.symm] with R hpsd hdiag hs hR
    set w : ℕ → ℝ := fun i => if i = 0 then 1 else
      if i % 2 = 1 then 1 / (δ * m) else -(1 / (δ * m)) with hw
    have hsplit : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (1 + 2 * m), f i =
        f 0 + ∑ j ∈ Finset.range m, (f (1 + 2 * j) + f (2 + 2 * j)) := by
      intro f
      have h1 : ∀ m : ℕ, ∑ i ∈ Finset.range (1 + 2 * m), f i =
          f 0 + ∑ j ∈ Finset.range m, (f (1 + 2 * j) + f (2 + 2 * j)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show 1 + 2 * (m + 1) = 1 + 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ,
              show 1 + 2 * m + 1 = 2 + 2 * m by ring]
          ring
      exact h1 m
    have hw1 : ∀ j, w (1 + 2 * j) = 1 / (δ * m) := fun j => by
      have h1 : (1 + 2 * j) % 2 = 1 := by omega
      have h2 : 1 + 2 * j ≠ 0 := by omega
      simp only [hw, h1, h2, ite_true, ite_false]
    have hw2 : ∀ j, w (2 + 2 * j) = -(1 / (δ * m)) := fun j => by
      have h1 : ¬ (2 + 2 * j) % 2 = 1 := by omega
      have h2 : 2 + 2 * j ≠ 0 := by omega
      simp only [hw, h1, h2, ite_false]
    have hw0 : w 0 = 1 := by simp [hw]
    have hl1 : ∀ j, triLab (1 + 2 * j) = 1 := fun j => by
      simp [triLab, show (1 + 2 * j) % 2 = 1 by omega]
    have hl2 : ∀ j, triLab (2 + 2 * j) = 2 := fun j => by
      simp [triLab]
    have hl0 : triLab 0 = 0 := by simp [triLab]
    set k := 1 / (δ * m) with hk
    have hk0 : 0 < k := by positivity
    -- overlap bounds
    have b01 : ∀ j < m, (R 0 (1 + 2 * j) : ℝ) ≤ t := fun j hj => by
      have h1 := hR 0 (by omega) (1 + 2 * j) (by omega) (by omega)
      rw [hl0, hl1] at h1
      exact (show (R 0 (1 + 2 * j) : ℝ) < t from h1).le
    have b02 : ∀ j < m, t + δ ≤ (R 0 (2 + 2 * j) : ℝ) := fun j hj => by
      have h1 := hR 0 (by omega) (2 + 2 * j) (by omega) (by omega)
      rw [hl0, hl2] at h1
      exact (show (R 0 (2 + 2 * j) : ℝ) ∈ Set.Ico (t + δ) u from h1).1
    have b11 : ∀ i < m, ∀ j < m, (R (1 + 2 * i) (1 + 2 * j) :
      ℝ) ≤ u + if i = j then 1 - u else 0 := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · have h1 := hR (1 + 2 * i) (by omega) (1 + 2 * j) (by omega) (by omega)
        rw [hl1, hl1] at h1
        simpa [hij] using (show (R (1 + 2 * i) (1 + 2 * j) : ℝ) < u from h1).le
    have b22 : ∀ i < m, ∀ j < m, (R (2 + 2 * i) (2 + 2 * j) :
      ℝ) ≤ u + if i = j then 1 - u else 0 := by
      intro i hi j hj
      by_cases hij : i = j
      · subst hij; simp [hdiag]
      · have h1 := hR (2 + 2 * i) (by omega) (2 + 2 * j) (by omega) (by omega)
        rw [hl2, hl2] at h1
        simpa [hij] using (show (R (2 + 2 * i) (2 + 2 * j) : ℝ) < u from h1).le
    have b12 : ∀ i < m, ∀ j < m, c ≤ (R (1 + 2 * i) (2 + 2 * j) : ℝ) := by
      intro i hi j hj
      have h1 := hR (1 + 2 * i) (by omega) (2 + 2 * j) (by omega) (by omega)
      rw [hl1, hl2] at h1
      exact (show (R (1 + 2 * i) (2 + 2 * j) : ℝ) ∈ Set.Ico c u from h1).1
    have hcu' : c < u := by
      have h1 := hR 1 (by omega) 2 (by omega) (by omega)
      rw [show triLab 1 = 1 from hl1 0, show triLab 2 = 2 from hl2 0] at h1
      have h2 : (R 1 2 : ℝ) ∈ Set.Ico c u := h1
      exact h2.1.trans_lt h2.2
    have hq := hpsd (1 + 2 * m) w
    rw [hsplit] at hq
    simp only [hsplit, hw0, hw1, hw2, hdiag] at hq
    -- the row of the point `0`
    have r0 : ∑ j ∈ Finset.range m, (1 * k * (R 0 (1 + 2 * j) :
      ℝ) + 1 * -k * (R 0 (2 + 2 * j) : ℝ)) ≤
        -1 := by
      calc _ ≤ ∑ j ∈ Finset.range m, (-(k * δ)) := Finset.sum_le_sum fun j hj => by
            have h1 := b01 j (Finset.mem_range.1 hj)
            have h2 := b02 j (Finset.mem_range.1 hj)
            nlinarith
        _ = -1 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hk]
            field_simp
    have r1 : ∑ i ∈ Finset.range m, (k * 1 * (R (1 + 2 * i) 0 : ℝ) + ∑ j ∈ Finset.range m,
        (k * k * (R (1 + 2 * i) (1 + 2 * j) : ℝ) + k * -k * (R (1 + 2 * i) (2 + 2 * j) : ℝ)) +
        (-k * 1 * (R (2 + 2 * i) 0 : ℝ) + ∑ j ∈ Finset.range m,
        (-k * k * (R (2 + 2 * i) (1 + 2 * j) : ℝ) + -k * -k * (R (2 + 2 * i) (2 + 2 * j) : ℝ)))) ≤
        ∑ i ∈ Finset.range m, (-(k * δ) + 2 * k ^ 2 * (m * (u - c) + 3)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have h1 := b01 i hi'
      have h2 := b02 i hi'
      have h3 : ∑ j ∈ Finset.range m,
          (k * k * (R (1 + 2 * i) (1 + 2 * j) : ℝ) + k * -k * (R (1 + 2 * i) (2 + 2 * j) : ℝ)) ≤
          ∑ j ∈ Finset.range m, (k ^ 2 * (u - c) + if i = j then k ^ 2 * (1 - u) else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h4 := b11 i hi' j (Finset.mem_range.1 hj)
        have h5 := b12 i hi' j (Finset.mem_range.1 hj)
        have h6 : 0 < k ^ 2 := by positivity
        split_ifs at h4 ⊢ <;> nlinarith
      have h3' : ∑ j ∈ Finset.range m,
          (-k * k * (R (2 + 2 * i) (1 + 2 * j) : ℝ) + -k * -k * (R (2 + 2 * i) (2 + 2 * j) : ℝ)) ≤
          ∑ j ∈ Finset.range m, (k ^ 2 * (u - c) + if i = j then k ^ 2 * (1 - u) else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h4 := b22 i hi' j (Finset.mem_range.1 hj)
        have h5 := b12 j (Finset.mem_range.1 hj) i hi'
        rw [hs] at h5
        have h6 : 0 < k ^ 2 := by positivity
        split_ifs at h4 ⊢ <;> nlinarith
      have h8 : ∑ j ∈ Finset.range m, (k ^ 2 * (u - c) + if i = j then k ^ 2 * (1 - u) else 0) =
          m * (k ^ 2 * (u - c)) + k ^ 2 * (1 - u) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.sum_ite_eq, ite_eq_left hi]
      rw [h8] at h3 h3'
      rw [hs (1 + 2 * i) 0, hs (2 + 2 * i) 0]
      have h6 : 0 < k ^ 2 := by positivity
      have h7 : 1 - u ≤ 3 := by linarith
      nlinarith
    have hfin : ∑ i ∈ Finset.range m, (-(k * δ) + 2 * k ^ 2 * (m * (u - c) + 3)) < 0 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : -(k * δ) + 2 * k ^ 2 * (m * (u - c) + 3) =
          1 / (δ ^ 2 * m ^ 2) * (2 * (m * (u - c) + 3) - δ ^ 2 * m) := by
        rw [hk]; field_simp; ring
      rw [h1]
      have h2 : 8 < m * δ ^ 2 := by rwa [div_lt_iff₀ hδ2] at hm8
      have h3 : 2 * (m * (u - c) + 3) - δ ^ 2 * m < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hm0 (mul_neg_of_pos_of_neg (by positivity) h3)
    linarith
  rw [measureReal_def, (measure_eq_zero_iff_ae_notMem).2 hbad] at hP
  simp at hP

/-- **Ultrametricity** of arrays with the Ghirlanda–Guerra identities. -/
private theorem GGArray.ultrametric [IsProbabilityMeasure μ] (h : GGArray μ) :
    ∀ᵐ R ∂μ, ∀ i j l, min (R i j : ℝ) (R j l) ≤ R i l := by
  -- the ordered case for the points `0, 1, 2`
  have h1 : ∀ᵐ R ∂μ, ¬ ((R 0 1 : ℝ) < R 0 2 ∧ (R 0 2 : ℝ) ≤ R 1 2) := by
    have hq : ∀ᵐ R ∂μ, ∀ δ t c : ℚ, 0 < δ → t + δ < c + δ ^ 2 / 8 → c + δ ^ 2 / 8 ≤ 2 → -1 ≤ c →
        R ∉ pat (triPat t δ c (c + δ ^ 2 / 8)) triLab 3 := by
      simp only [ae_all_iff]
      intro δ t c hδ h1 h2 h3
      have h4 := h.triPat_null (t := t) (δ := δ) (c := c) (u := (c + δ ^ 2 / 8 : ℝ))
        (by exact_mod_cast hδ) (by exact_mod_cast h1) le_rfl (by exact_mod_cast h2)
        (by exact_mod_cast h3)
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h4
      exact measure_eq_zero_iff_ae_notMem.1 h4
    filter_upwards [hq, h.symm, h.nonneg] with R hR hs hnn ⟨ha, hb⟩
    set a := (R 0 1 : ℝ)
    set b := (R 0 2 : ℝ)
    set d := (R 1 2 : ℝ)
    have hd1 : d ≤ 1 := (R 1 2).2.2
    have ha0 : 0 ≤ a := hnn 0 1
    have hb0 : 0 ≤ b := hnn 0 2
    have hd0 : 0 ≤ d := hnn 1 2
    have hb1 : b ≤ 1 := (R 0 2).2.2
    obtain ⟨δ, hδ0, hδ1⟩ := exists_rat_btwn (show (0 : ℝ) < (b - a) / 2 by linarith)
    obtain ⟨t, ht0, ht1⟩ := exists_rat_btwn (show a < b - δ by linarith)
    have hδ2 : (0 : ℝ) < (δ : ℝ) ^ 2 / 8 := by positivity
    obtain ⟨c, hc0, hc1⟩ := exists_rat_btwn (show d - (δ : ℝ) ^ 2 / 8 < d by linarith)
    have hδ3 : (δ : ℝ) ^ 2 / 8 ≤ 1 := by nlinarith
    refine hR δ t c (by exact_mod_cast hδ0) ?_ ?_ ?_ ?_
    · have : (t : ℝ) + δ < c + (δ : ℝ) ^ 2 / 8 := by linarith
      exact_mod_cast this
    · have : (c : ℝ) + (δ : ℝ) ^ 2 / 8 ≤ 2 := by linarith
      exact_mod_cast this
    · have : (-1 : ℝ) ≤ c := by linarith
      exact_mod_cast this
    · have l0 : triLab 0 = 0 := by simp [triLab]
      have l1 : triLab 1 = 1 := by simp [triLab]
      have l2 : triLab 2 = 2 := by simp [triLab]
      have e01 : a ∈ Set.Iio (t : ℝ) := ht0
      have e02 : b ∈ Set.Ico ((t : ℝ) + δ) (c + (δ : ℝ) ^ 2 / 8) := ⟨by linarith, by linarith⟩
      have e12 : d ∈ Set.Ico (c : ℝ) (c + (δ : ℝ) ^ 2 / 8) := ⟨hc1.le, by linarith⟩
      intro i hi j hj hij
      interval_cases i <;> interval_cases j <;> try exact absurd rfl hij
      · rw [l0, l1]; exact e01
      · rw [l0, l2]; exact e02
      · rw [l0, l1, hs 1 0]; exact e01
      · rw [l1, l2]; exact e12
      · rw [l0, l2, hs 2 0]; exact e02
      · rw [l1, l2, hs 2 1]; exact e12
  have h2 : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ∀ᵐ R ∂μ, ¬ ((R i j : ℝ) < R i l ∧ (R i l : ℝ) ≤ R j l) := by
    intro i j l hij hil hjl
    obtain ⟨ρ, hρ, hρ'⟩ := exists_injective_extend ![i, j, l] (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all)
    have e0 : ρ 0 = i := hρ' 0
    have e1 : ρ 1 = j := hρ' 1
    have e2 : ρ 2 = l := hρ' 2
    filter_upwards [h.ae_perm hρ h1] with R hR
    simpa [Arr.perm, e0, e1, e2] using hR
  have h3 : ∀ᵐ R ∂μ, ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ¬ ((R i j : ℝ) < R i l ∧ (R i l : ℝ) ≤ R j l) := by
    simp only [ae_all_iff]
    exact fun i j l a b c => h2 i j l a b c
  filter_upwards [h3, h.symm, h.diag] with R hR hs hd i j l
  by_cases hij : i = j
  · subst hij; exact min_le_right _ _
  by_cases hjl : j = l
  · subst hjl; exact min_le_left _ _
  by_cases hil : i = l
  · subst hil
    rw [hd]
    exact (min_le_left _ _).trans (R i j).2.2
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  rcases le_total (R i j : ℝ) (R j l) with h4 | h4
  · exact hR i l j hil hij (Ne.symm hjl) ⟨hlt.1, by rw [hs l j]; exact h4⟩
  · exact hR l i j (Ne.symm hil) (Ne.symm hjl) hij ⟨by rw [hs l i, hs l j]; exact hlt.2,
      by rw [hs l j]; exact h4⟩

end Ultrametric

/-! ### Level arrays and representatives -/

/-- Symmetric ultrametric arrays of levels with top level `k`. -/
private structure Lev (k : ℕ) (L : ℕ → ℕ → ℕ) : Prop where
  symm : ∀ i j, L i j = L j i
  diag : ∀ i, L i i = k
  ultra : ∀ i j l, min (L i j) (L j l) ≤ L i l

/-- The first point of the class of `l` at level `j`. -/
private def rep (L : ℕ → ℕ → ℕ) (j l : ℕ) : ℕ :=
  Nat.find (p := fun i => i = l ∨ j ≤ L i l) ⟨l, Or.inl rfl⟩

section Levels

variable {k : ℕ} {L : ℕ → ℕ → ℕ}

private theorem rep_le (L : ℕ → ℕ → ℕ) (j l : ℕ) : rep L j l ≤ l := Nat.find_min' _ (Or.inl rfl)

private theorem rep_le_of_le {j i l : ℕ} (hij : j ≤ L i l) : rep L j l ≤ i :=
  Nat.find_min' _ (Or.inr hij)

private theorem Lev.le_rep (h : Lev k L) {j : ℕ} (hj : j ≤ k) (l : ℕ) : j ≤ L (rep L j l) l := by
  have h1 : rep L j l = l ∨ j ≤ L (rep L j l) l :=
    Nat.find_spec (p := fun i => i = l ∨ j ≤ L i l) ⟨l, Or.inl rfl⟩
  rcases h1 with h1 | h1
  · rw [h1, h.diag]; exact hj
  · exact h1

private theorem Lev.trans (h : Lev k L) {j a b c : ℕ} (h1 : j ≤ L a b) (h2 : j ≤ L b c) :
    j ≤ L a c := (le_min h1 h2).trans (h.ultra a b c)

private theorem Lev.le_top (h : Lev k L) (i l : ℕ) : L i l ≤ k := by
  have h1 := h.ultra i l i
  rwa [h.symm l i, min_self, h.diag] at h1

private theorem Lev.rep_congr (h : Lev k L) {j i l : ℕ} (hij : j ≤ L i l) :
    rep L j i = rep L j l := by
  have hj := hij.trans (h.le_top i l)
  have hji : j ≤ L l i := by rw [h.symm]; exact hij
  exact le_antisymm (rep_le_of_le (h.trans (h.le_rep hj l) hji))
    (rep_le_of_le (h.trans (h.le_rep hj i) hij))

private theorem Lev.rep_rep (h : Lev k L) {i j : ℕ} (hj : j ≤ k) (hi : i ≤ j) (l : ℕ) :
    rep L i (rep L j l) = rep L i l := h.rep_congr (hi.trans (h.le_rep hj l))

private theorem Lev.le_of_rep_eq (h : Lev k L) {j i l : ℕ} (hj : j ≤ k)
    (he : rep L j i = rep L j l) : j ≤ L i l := by
  have h1 := h.le_rep hj i
  rw [he, h.symm] at h1
  exact h.trans h1 (h.le_rep hj l)

/-- Representatives at `l` depend only on the column `i ↦ L i l` for `i ≤ l`. -/
private theorem rep_local {L L' : ℕ → ℕ → ℕ} {l : ℕ} (h : ∀ i ≤ l, L i l = L' i l) (j : ℕ) :
    rep L j l = rep L' j l := by
  refine le_antisymm (Nat.find_min' _ ?_) (Nat.find_min' _ ?_)
  · have h1 : rep L' j l = l ∨ j ≤ L' (rep L' j l) l :=
      Nat.find_spec (p := fun i => i = l ∨ j ≤ L' i l) ⟨l, Or.inl rfl⟩
    rwa [← h _ (rep_le L' j l)] at h1
  · have h1 : rep L j l = l ∨ j ≤ L (rep L j l) l :=
      Nat.find_spec (p := fun i => i = l ∨ j ≤ L i l) ⟨l, Or.inl rfl⟩
    rwa [h _ (rep_le L j l)] at h1

/-- The field of the point `l` after `j` levels, built from the noise `η`. -/
private noncomputable def fld (b h : ℝ) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => h
  | j + 1 => fld b h L η l j + b * η (rep L (j + 1) l, j)

private theorem fld_rep (hL : Lev k L) (b h : ℝ) (η : ℕ × ℕ → ℝ) {j : ℕ} (hj : j ≤ k) (l : ℕ)
    {i : ℕ} (hi : i ≤ j) : fld b h L η (rep L j l) i = fld b h L η l i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [fld, fld, ih (by omega), hL.rep_rep hj hi]

private theorem fld_update (b h : ℝ) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) {n j l i : ℕ}
    (hl : l < n ∨ i ≤ j) (x : ℝ) :
    fld b h L (Function.update η (n, j) x) l i = fld b h L η l i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fld, fld, ih (hl.imp id (by omega)), Function.update_of_ne]
    intro he
    have h1 : rep L (i + 1) l = n := (Prod.mk.inj he).1
    have h2 : i = j := (Prod.mk.inj he).2
    have h3 := rep_le L (i + 1) l
    omega

private theorem measurable_fld (b h : ℝ) (L : ℕ → ℕ → ℕ) (l j : ℕ) :
    Measurable fun η => fld b h L η l j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih => simp only [fld]; fun_prop

private theorem fld_local {L L' : ℕ → ℕ → ℕ} {l : ℕ} (hL : ∀ i ≤ l, L i l = L' i l) (b h : ℝ)
    (η : ℕ × ℕ → ℝ) (j : ℕ) : fld b h L η l j = fld b h L' η l j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [fld, fld, ih, rep_local hL]

end Levels

/-! ### The noise -/

/-- Independent standard Gaussian variables indexed by points and levels. -/
private noncomputable def noise : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 0 1

private instance instIsProbabilityMeasureNoise : IsProbabilityMeasure noise := by
  unfold noise
  infer_instance

/-- Resampling one coordinate preserves the law of the noise. -/
private theorem measurePreserving_update (c : ℕ × ℕ) :
    MeasurePreserving (fun p : (ℕ × ℕ → ℝ) × ℝ => Function.update p.1 c p.2)
      (noise.prod (gaussianReal 0 1)) noise := by
  have hm : Measurable fun p : (ℕ × ℕ → ℝ) × ℝ => Function.update p.1 c p.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i = c
    · subst hi; simpa using measurable_snd
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hc : c ∈ s
  · have h1 : (fun p : (ℕ × ℕ → ℝ) × ℝ => Function.update p.1 c p.2) ⁻¹' (s : Set (ℕ × ℕ)).pi t =
        ((s.erase c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).pi t ×ˢ t c := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h i hi.2
          rwa [Function.update_of_ne hi.1] at this
        · have := h c hc
          rwa [Function.update_self] at this
      · rintro ⟨h1, h2⟩ i hi
        by_cases hic : i = c
        · subst hic; rwa [Function.update_self]
        · rw [Function.update_of_ne hic]; exact h1 i ⟨hic, hi⟩
    rw [h1, Measure.prod_prod, noise, Measure.infinitePi_pi _ fun i _ => ht i, mul_comm,
      Finset.mul_prod_erase s (fun i => gaussianReal 0 1 (t i)) hc]
  · have h1 : (fun p : (ℕ × ℕ → ℝ) × ℝ => Function.update p.1 c p.2) ⁻¹' (s : Set (ℕ × ℕ)).pi t =
        (s : Set (ℕ × ℕ)).pi t ×ˢ Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (fun h : i = c => hc (by rw [← h]; exact hi))]
    rw [h1, Measure.prod_prod, noise, Measure.infinitePi_pi _ fun i _ => ht i, measure_univ,
      mul_one]

private theorem integral_noise_update (c : ℕ × ℕ) {F : (ℕ × ℕ → ℝ) → ℝ} (hF : Measurable F)
    {C : ℝ} (hC : ∀ η, |F η| ≤ C) :
    ∫ η, F η ∂noise = ∫ η, ∫ x, F (Function.update η c x) ∂gaussianReal 0 1 ∂noise := by
  have h1 := measurePreserving_update c
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable hF.aestronglyMeasurable, h1.map_eq,
    integral_prod]
  exact Integrable.of_bound (hF.comp h1.measurable).aestronglyMeasurable C
    (ae_of_all _ fun p => hC _)

private theorem integrable_noise {F : (ℕ × ℕ → ℝ) → ℝ} (hF : Measurable F) {C : ℝ}
    (hC : ∀ η, |F η| ≤ C) : Integrable F noise :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun _p => hC _)

/-! ### The tilted cascade -/

/-- The data of a cascade: the number of levels, the parameters, the step size, the starting
point, the level functions and their derivatives with respect to a parameter. -/
private structure Par where
  /-- The number of levels. -/
  k : ℕ
  /-- The parameters of the levels. -/
  m : ℕ → ℝ
  /-- The step size. -/
  b : ℝ
  /-- The starting point. -/
  h : ℝ
  /-- The level functions. -/
  Φ : ℕ → ℝ → ℝ → ℝ
  /-- The derivatives of the level functions. -/
  Ψ : ℕ → ℝ → ℝ → ℝ

/-- The regularity of the level functions and the recursion between their derivatives. -/
private structure Casc (P : Par) (K B : ℝ) (U : Set ℝ) : Prop where
  mΦ : ∀ j ≤ P.k, ∀ s ∈ U, Measurable (P.Φ j s)
  mΨ : ∀ j ≤ P.k, ∀ s ∈ U, Measurable (P.Ψ j s)
  bΦ : ∀ j ≤ P.k, ∀ s ∈ U, ∀ y, |P.Φ j s y| ≤ K
  bΨ : ∀ j ≤ P.k, ∀ s ∈ U, ∀ y, |P.Ψ j s y| ≤ B
  dΦ : ∀ j ≤ P.k, ∀ s ∈ U, ∀ y, HasDerivAt (fun s => P.Φ j s y) (P.Ψ j s y) s
  dtop : ∀ s ∈ U, ∀ y, HasDerivAt (fun s => P.Ψ P.k s y) (-(P.Ψ P.k s y) ^ 2) s
  tilt : ∀ j < P.k, ∀ s ∈ U, ∀ y, ∫ x, P.Ψ (j + 1) s (y + P.b * x) *
    Real.exp (P.m (j + 1) * (P.Φ (j + 1) s (y + P.b * x) - P.Φ j s y)) ∂gaussianReal 0 1 =
      P.Ψ j s y
  m0 : ∀ j, 0 ≤ P.m j
  m1 : ∀ j, P.m j ≤ 1

namespace Par

/-- The field of the point `l` after `j` levels. -/
private noncomputable def f (P : Par) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) (l j : ℕ) : ℝ :=
  fld P.b P.h L η l j

/-- The density of the level `i + 1` at the point `l`, if `l` is the first point of its class. -/
private noncomputable def wgt (P : Par) (L : ℕ → ℕ → ℕ) (s : ℝ) (η : ℕ × ℕ → ℝ) (l i : ℕ) : ℝ :=
  if rep L (i + 1) l = l then
    Real.exp (P.m (i + 1) * (P.Φ (i + 1) s (P.f L η l (i + 1)) - P.Φ i s (P.f L η l i))) else 1

/-- The factor of the point `l`. -/
private noncomputable def fac (P : Par) (L : ℕ → ℕ → ℕ) (s : ℝ) (η : ℕ × ℕ → ℝ) (l : ℕ) : ℝ :=
  P.Ψ P.k s (P.f L η l P.k) * ∏ i ∈ Finset.range P.k, P.wgt L s η l i

/-- The product of the factors of the first `n` points. -/
private noncomputable def bse (P : Par) (L : ℕ → ℕ → ℕ) (s : ℝ) (n : ℕ) (η : ℕ × ℕ → ℝ) : ℝ :=
  ∏ l ∈ Finset.range n, P.fac L s η l

/-- The increment of the derivative along the level `i + 1`. -/
private noncomputable def inc (P : Par) (L : ℕ → ℕ → ℕ) (s : ℝ) (η : ℕ × ℕ → ℝ) (l i : ℕ) : ℝ :=
  P.Ψ (i + 1) s (P.f L η l (i + 1)) - P.Ψ i s (P.f L η l i)

/-- The increment along the level `i + 1`, counted at the first point of each class. -/
private noncomputable def del (P : Par) (L : ℕ → ℕ → ℕ) (s : ℝ) (η : ℕ × ℕ → ℝ) (l i : ℕ) : ℝ :=
  if rep L (i + 1) l = l then P.inc L s η l i else 0

end Par

section Cascade

variable {P : Par} {K B : ℝ} {U : Set ℝ} {L : ℕ → ℕ → ℕ} {s : ℝ}

private theorem Casc.K_nonneg (h : Casc P K B U) (hs : s ∈ U) : 0 ≤ K :=
  (abs_nonneg _).trans (h.bΦ 0 (Nat.zero_le _) s hs 0)

private theorem Casc.B_nonneg (h : Casc P K B U) (hs : s ∈ U) : 0 ≤ B :=
  (abs_nonneg _).trans (h.bΨ 0 (Nat.zero_le _) s hs 0)

private theorem Casc.exp_le (h : Casc P K B U) (hs : s ∈ U) {i : ℕ} (hi : i < P.k) (x y : ℝ) :
    Real.exp (P.m (i + 1) * (P.Φ (i + 1) s x - P.Φ i s y)) ≤ Real.exp (2 * K) := by
  rw [Real.exp_le_exp]
  have h1 := abs_le.1 (h.bΦ (i + 1) hi s hs x)
  have h2 := abs_le.1 (h.bΦ i hi.le s hs y)
  have h3 := h.m0 (i + 1)
  have h4 := h.m1 (i + 1)
  have h5 := h.K_nonneg hs
  nlinarith

private theorem Casc.abs_wgt_le (h : Casc P K B U) (hs : s ∈ U) {i : ℕ} (hi : i < P.k)
    (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) (l : ℕ) : |P.wgt L s η l i| ≤ Real.exp (2 * K) := by
  unfold Par.wgt
  split_ifs
  · rw [abs_of_pos (Real.exp_pos _)]
    exact h.exp_le hs hi _ _
  · rw [abs_one]
    exact Real.one_le_exp (by have := h.K_nonneg hs; positivity)

private theorem Casc.abs_prod_wgt_le (h : Casc P K B U) (hs : s ∈ U) {j : ℕ} (hj : j ≤ P.k)
    (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) (l : ℕ) :
    |∏ i ∈ Finset.range j, P.wgt L s η l i| ≤ Real.exp (2 * K) ^ P.k := by
  rw [Finset.abs_prod]
  calc _ ≤ ∏ _i ∈ Finset.range j, Real.exp (2 * K) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi =>
          h.abs_wgt_le hs ((Finset.mem_range.1 hi).trans_le hj) L η l
    _ = Real.exp (2 * K) ^ j := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ _ := pow_le_pow_right₀ (Real.one_le_exp (by have := h.K_nonneg hs; positivity)) hj

private theorem Casc.abs_fac_le (h : Casc P K B U) (hs : s ∈ U) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ)
    (l : ℕ) : |P.fac L s η l| ≤ B * Real.exp (2 * K) ^ P.k := by
  unfold Par.fac
  rw [abs_mul]
  exact mul_le_mul (h.bΨ _ le_rfl s hs _) (h.abs_prod_wgt_le hs le_rfl L η l) (abs_nonneg _)
    (h.B_nonneg hs)

private theorem Casc.abs_bse_le (h : Casc P K B U) (hs : s ∈ U) (L : ℕ → ℕ → ℕ) (n : ℕ)
    (η : ℕ × ℕ → ℝ) : |P.bse L s n η| ≤ (B * Real.exp (2 * K) ^ P.k) ^ n := by
  unfold Par.bse
  rw [Finset.abs_prod]
  calc _ ≤ ∏ _l ∈ Finset.range n, B * Real.exp (2 * K) ^ P.k :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => h.abs_fac_le hs L η l
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

private theorem Casc.abs_inc_le (h : Casc P K B U) (hs : s ∈ U) {i : ℕ} (hi : i < P.k)
    (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) (l : ℕ) : |P.inc L s η l i| ≤ B + B :=
  (abs_sub _ _).trans (add_le_add (h.bΨ _ hi s hs _) (h.bΨ _ hi.le s hs _))

private theorem Casc.abs_del_le (h : Casc P K B U) (hs : s ∈ U) {i : ℕ} (hi : i < P.k)
    (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) (l : ℕ) : |P.del L s η l i| ≤ B + B := by
  unfold Par.del
  split_ifs
  · exact h.abs_inc_le hs hi L η l
  · rw [abs_zero]
    have := h.B_nonneg hs
    positivity

private theorem Par.measurable_f (P : Par) (L : ℕ → ℕ → ℕ) (l j : ℕ) :
    Measurable fun η => P.f L η l j := measurable_fld _ _ _ _ _

private theorem Casc.measurable_wgt (h : Casc P K B U) (hs : s ∈ U) {i : ℕ} (hi : i < P.k)
    (L : ℕ → ℕ → ℕ) (l : ℕ) : Measurable fun η => P.wgt L s η l i := by
  unfold Par.wgt
  split_ifs
  · exact ((((h.mΦ _ hi s hs).comp (P.measurable_f L l _)).sub
      ((h.mΦ _ hi.le s hs).comp (P.measurable_f L l _))).const_mul _).exp
  · exact measurable_const

private theorem Casc.measurable_prod_wgt (h : Casc P K B U) (hs : s ∈ U) {j : ℕ} (hj : j ≤ P.k)
    (L : ℕ → ℕ → ℕ) (l : ℕ) : Measurable fun η => ∏ i ∈ Finset.range j, P.wgt L s η l i :=
  Finset.measurable_prod _ fun _i hi =>
    h.measurable_wgt hs ((Finset.mem_range.1 hi).trans_le hj) L l

private theorem Casc.measurable_bse (h : Casc P K B U) (hs : s ∈ U) (L : ℕ → ℕ → ℕ) (n : ℕ) :
    Measurable (P.bse L s n) := by
  unfold Par.bse Par.fac
  exact Finset.measurable_prod _ fun l _ => ((h.mΨ _ le_rfl s hs).comp (P.measurable_f L l _)).mul
    (h.measurable_prod_wgt hs le_rfl L l)

private theorem Casc.measurable_inc (h : Casc P K B U) (hs : s ∈ U) {i : ℕ} (hi : i < P.k)
    (L : ℕ → ℕ → ℕ) (l : ℕ) : Measurable fun η => P.inc L s η l i :=
  ((h.mΨ _ hi s hs).comp (P.measurable_f L l _)).sub
    ((h.mΨ _ hi.le s hs).comp (P.measurable_f L l _))

private theorem Casc.measurable_del (h : Casc P K B U) (hs : s ∈ U) {i : ℕ} (hi : i < P.k)
    (L : ℕ → ℕ → ℕ) (l : ℕ) : Measurable fun η => P.del L s η l i := by
  unfold Par.del
  split_ifs
  · exact h.measurable_inc hs hi L l
  · exact measurable_const

private theorem Casc.integrable_bse_mul (h : Casc P K B U) (hs : s ∈ U) (L : ℕ → ℕ → ℕ) (n : ℕ)
    {F : (ℕ × ℕ → ℝ) → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ η, |F η| ≤ C) :
    Integrable (fun η => P.bse L s n η * F η) noise := by
  refine integrable_noise ((h.measurable_bse hs L n).mul hF)
    (C := (B * Real.exp (2 * K) ^ P.k) ^ n * C) fun η => ?_
  rw [abs_mul]
  have h1 := h.B_nonneg hs
  exact mul_le_mul (h.abs_bse_le hs L n η) (hC η) (abs_nonneg _) (by positivity)

private theorem Par.bse_update (P : Par) (L : ℕ → ℕ → ℕ) (s : ℝ) (n j : ℕ) (η : ℕ × ℕ → ℝ)
    (x : ℝ) : P.bse L s n (Function.update η (n, j) x) = P.bse L s n η := by
  unfold Par.bse Par.fac Par.wgt Par.f
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  simp only [fld_update P.b P.h L η (Or.inl hl')]

/-- The increment along a level is the increment at the first point of the class. -/
private theorem Par.sum_del (P : Par) (hL : Lev P.k L) (s : ℝ) (η : ℕ × ℕ → ℝ) {i : ℕ}
    (hi : i < P.k) (n l : ℕ) :
    ∑ r ∈ Finset.range n, (if i + 1 ≤ L r l then (1 : ℝ) else 0) * P.del L s η r i =
      if rep L (i + 1) l < n then P.inc L s η l i else 0 := by
  have h1 : ∀ r, (if i + 1 ≤ L r l then (1 : ℝ) else 0) * P.del L s η r i =
      if r = rep L (i + 1) l then P.inc L s η l i else 0 := by
    intro r
    by_cases hr : r = rep L (i + 1) l
    · have h2 : i + 1 ≤ L r l := by rw [hr]; exact hL.le_rep hi l
      have h3 : rep L (i + 1) r = r := by rw [hL.rep_congr h2, ← hr]
      rw [ite_eq_left h2, Par.del, ite_eq_left h3, ite_eq_left hr, one_mul]
      unfold Par.inc Par.f
      rw [hr, fld_rep hL _ _ η hi l le_rfl, fld_rep hL _ _ η hi l (Nat.le_succ i)]
    · rw [ite_eq_right hr]
      by_cases h2 : i + 1 ≤ L r l
      · have h3 : rep L (i + 1) r ≠ r := fun h3 => hr (by rw [← hL.rep_congr h2, h3])
        rw [Par.del, ite_eq_right h3, mul_zero]
      · rw [ite_eq_right h2, zero_mul]
  simp only [h1, Finset.sum_ite_eq', Finset.mem_range]

/-- **Integrating out the last point.** -/
private theorem Casc.integral_bse_succ (h : Casc P K B U) (hs : s ∈ U) (hL : Lev P.k L) (n : ℕ) :
    ∫ η, P.bse L s (n + 1) η ∂noise = P.Ψ 0 s P.h * ∫ η, P.bse L s n η ∂noise +
      ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n, (if i + 1 ≤ L l n then (1 : ℝ) else 0) *
        ∫ η, P.bse L s n η * P.del L s η l i ∂noise := by
  set I : ℕ → ℝ := fun j => ∫ η, P.bse L s n η *
    (P.Ψ j s (P.f L η n j) * ∏ i ∈ Finset.range j, P.wgt L s η n i) ∂noise with hI
  have hB := h.B_nonneg hs
  have hstep : ∀ j < P.k, I (j + 1) = I j +
      if rep L (j + 1) n < n then ∫ η, P.bse L s n η * P.inc L s η n j ∂noise else 0 := by
    intro j hj
    by_cases hr : rep L (j + 1) n < n
    · have h1 : ∀ i ≤ j, rep L (i + 1) n ≠ n := fun i hi => by
        have h2 := hL.le_rep (j := j + 1) hj n
        have h3 := rep_le_of_le (L := L) (j := i + 1) ((by omega : i + 1 ≤ j + 1).trans h2)
        omega
      have h2 : ∀ j' ≤ j + 1, ∀ η, ∏ i ∈ Finset.range j', P.wgt L s η n i = 1 := fun j' hj' η =>
        Finset.prod_eq_one fun i hi => by
          rw [Par.wgt, ite_eq_right (h1 i (by have := Finset.mem_range.1 hi; omega))]
      rw [ite_eq_left hr]
      simp only [hI, h2 _ le_rfl, h2 j (Nat.le_succ j), mul_one]
      refine Eq.trans ?_ (integral_add
        (h.integrable_bse_mul hs L n ((h.mΨ _ hj.le s hs).comp (P.measurable_f L n _))
          fun η => h.bΨ _ hj.le s hs _)
        (h.integrable_bse_mul hs L n
          (h.measurable_inc hs hj L n) fun η => h.abs_inc_le hs hj L η n))
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      simp only [Par.inc]
      ring
    · have hr' : rep L (j + 1) n = n := le_antisymm (rep_le _ _ _) (not_lt.1 hr)
      rw [ite_eq_right hr, add_zero]
      simp only [hI]
      have hm : Measurable fun η => P.Ψ (j + 1) s (P.f L η n (j + 1)) *
          ∏ i ∈ Finset.range (j + 1), P.wgt L s η n i :=
        ((h.mΨ _ hj s hs).comp (P.measurable_f L n _)).mul (h.measurable_prod_wgt hs hj L n)
      have hb : ∀ η, |P.bse L s n η * (P.Ψ (j + 1) s (P.f L η n (j + 1)) *
          ∏ i ∈ Finset.range (j + 1), P.wgt L s η n i)| ≤
          (B * Real.exp (2 * K) ^ P.k) ^ n * (B * Real.exp (2 * K) ^ P.k) := by
        intro η
        rw [abs_mul, abs_mul]
        exact mul_le_mul (h.abs_bse_le hs L n η) (mul_le_mul (h.bΨ _ hj s hs _)
          (h.abs_prod_wgt_le hs hj L η n) (abs_nonneg _) hB) (by positivity) (by positivity)
      have hmm : Measurable fun η => P.bse L s n η * (P.Ψ (j + 1) s (P.f L η n (j + 1)) *
          ∏ i ∈ Finset.range (j + 1), P.wgt L s η n i) := (h.measurable_bse hs L n).mul hm
      rw [integral_noise_update (n, j) hmm hb]
      refine integral_congr_ae (ae_of_all _ fun η => ?_)
      have hf : ∀ x, P.f L (Function.update η (n, j) x) n j = P.f L η n j := fun x =>
        fld_update _ _ _ _ (Or.inr le_rfl) x
      have hf1 : ∀ x, P.f L (Function.update η (n, j) x) n (j + 1) = P.f L η n j + P.b * x := by
        intro x
        change fld _ _ _ _ _ _ + _ * _ = _
        rw [hr', Function.update_self]
        congr 1
        exact hf x
      have hp : ∀ x, ∏ i ∈ Finset.range j, P.wgt L s (Function.update η (n, j) x) n i =
          ∏ i ∈ Finset.range j, P.wgt L s η n i := by
        intro x
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        unfold Par.wgt Par.f
        rw [fld_update _ _ _ _ (Or.inr hi') x, fld_update _ _ _ _ (Or.inr hi'.le) x]
      have hw : ∀ x, P.wgt L s (Function.update η (n, j) x) n j = Real.exp (P.m (j + 1) *
          (P.Φ (j + 1) s (P.f L η n j + P.b * x) - P.Φ j s (P.f L η n j))) := by
        intro x
        rw [Par.wgt, ite_eq_left hr', hf1, hf]
      simp only [Finset.prod_range_succ, P.bse_update, hf1, hp, hw]
      have h3 : ∀ x, P.bse L s n η * (P.Ψ (j + 1) s (P.f L η n j + P.b * x) *
          ((∏ i ∈ Finset.range j, P.wgt L s η n i) * Real.exp (P.m (j + 1) *
          (P.Φ (j + 1) s (P.f L η n j + P.b * x) - P.Φ j s (P.f L η n j))))) =
          (P.bse L s n η * ∏ i ∈ Finset.range j, P.wgt L s η n i) *
          (P.Ψ (j + 1) s (P.f L η n j + P.b * x) * Real.exp (P.m (j + 1) *
          (P.Φ (j + 1) s (P.f L η n j + P.b * x) - P.Φ j s (P.f L η n j)))) := fun x => by ring
      simp only [h3]
      rw [integral_const_mul, h.tilt j hj s hs]
      ring
  have hsum : ∀ j ≤ P.k, I j = I 0 + ∑ i ∈ Finset.range j,
      if rep L (i + 1) n < n then ∫ η, P.bse L s n η * P.inc L s η n i ∂noise else 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih => rw [hstep j hj, ih (by omega), Finset.sum_range_succ, add_assoc]
  have h0 : I 0 = P.Ψ 0 s P.h * ∫ η, P.bse L s n η ∂noise := by
    simp only [hI, Finset.range_zero, Finset.prod_empty, mul_one, Par.f, fld]
    rw [integral_mul_const, mul_comm]
  have hk : ∫ η, P.bse L s (n + 1) η ∂noise = I P.k := by
    simp only [hI, Par.bse, Finset.prod_range_succ, Par.fac]
  rw [hk, hsum _ le_rfl, h0]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have h4 : ∀ l ∈ Finset.range n, Integrable (fun η => (if i + 1 ≤ L l n then (1 : ℝ) else 0) *
      (P.bse L s n η * P.del L s η l i)) noise := fun l _ =>
    (h.integrable_bse_mul hs L n (h.measurable_del hs hi' L l)
      fun η => h.abs_del_le hs hi' L η l).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ h4]
  have h5 : ∀ η, ∑ l ∈ Finset.range n, (if i + 1 ≤ L l n then (1 : ℝ) else 0) *
      (P.bse L s n η * P.del L s η l i) =
      P.bse L s n η * if rep L (i + 1) n < n then P.inc L s η n i else 0 := by
    intro η
    rw [← P.sum_del hL s η hi' n n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [h5]
  split_ifs
  · rfl
  · simp

/-- The sum of the top derivatives, written with the increments at the first points of the
classes. -/
private theorem Par.sum_top (P : Par) (hL : Lev P.k L) (s : ℝ) (η : ℕ × ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ Finset.range n, P.Ψ P.k s (P.f L η l P.k) = n * P.Ψ 0 s P.h +
      ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n,
        (∑ l' ∈ Finset.range n, if i + 1 ≤ L l l' then (1 : ℝ) else 0) * P.del L s η l i := by
  have h1 : ∀ l ∈ Finset.range n, P.Ψ P.k s (P.f L η l P.k) = P.Ψ 0 s P.h +
      ∑ i ∈ Finset.range P.k, ∑ r ∈ Finset.range n,
        (if i + 1 ≤ L r l then (1 : ℝ) else 0) * P.del L s η r i := by
    intro l hl
    have h2 : ∑ i ∈ Finset.range P.k, P.inc L s η l i =
        P.Ψ P.k s (P.f L η l P.k) - P.Ψ 0 s (P.f L η l 0) :=
      Finset.sum_range_sub (fun i => P.Ψ i s (P.f L η l i)) P.k
    have h3 : P.f L η l 0 = P.h := rfl
    rw [Finset.sum_congr rfl fun i hi => P.sum_del hL s η (Finset.mem_range.1 hi) n l]
    rw [Finset.sum_congr rfl fun i _ => ite_eq_left
      ((rep_le L (i + 1) l).trans_lt (Finset.mem_range.1 hl)), h2, h3]
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm

end Cascade

/-! ### The recursion of the level functions -/

/-- One step of the recursion: `y ↦ (1 / m) log E exp(m f(y + b x))`, or `y ↦ E f(y + b x)` when
`m = 0`, for a standard Gaussian variable `x`. -/
private noncomputable def stp (b m : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  if m = 0 then ∫ x, f (y + b * x) ∂gaussianReal 0 1
  else 1 / m * Real.log (∫ x, Real.exp (m * f (y + b * x)) ∂gaussianReal 0 1)

/-- The tilted mean of `g` in one step of the recursion for `f`. -/
private noncomputable def dstp (b m : ℝ) (f g : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x, g (y + b * x) * Real.exp (m * (f (y + b * x) - stp b m f y)) ∂gaussianReal 0 1

section Step

variable {b m K B : ℝ} {f g : ℝ → ℝ}

private theorem measurable_gauss_param {F : ℝ → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable fun y => ∫ x, F y x ∂gaussianReal 0 1 :=
  (hF.stronglyMeasurable.integral_prod_right' (ν := gaussianReal 0 1)).measurable

private theorem measurable_shift (hf : Measurable f) (b : ℝ) :
    Measurable (Function.uncurry fun y x : ℝ => f (y + b * x)) := by
  refine hf.comp ?_
  exact measurable_fst.add (measurable_snd.const_mul b)

private theorem measurable_shift' (hf : Measurable f) (b y : ℝ) :
    Measurable fun x : ℝ => f (y + b * x) :=
  hf.comp ((measurable_id.const_mul b).const_add y)

private theorem measurable_stp (hf : Measurable f) (b m : ℝ) : Measurable (stp b m f) := by
  unfold stp
  split_ifs
  · exact measurable_gauss_param (measurable_shift hf b)
  · refine Measurable.const_mul (Real.measurable_log.comp ?_) _
    exact measurable_gauss_param (F := fun y x => Real.exp (m * f (y + b * x)))
      ((measurable_shift hf b).const_mul m).exp

private theorem measurable_dstp (hf : Measurable f) (hg : Measurable g) (b m : ℝ) :
    Measurable (dstp b m f g) := by
  unfold dstp
  refine measurable_gauss_param
    (F := fun y x => g (y + b * x) * Real.exp (m * (f (y + b * x) - stp b m f y))) ?_
  exact (measurable_shift hg b).mul
    (((measurable_shift hf b).sub ((measurable_stp hf b m).comp measurable_fst)).const_mul m).exp

private theorem integrable_gauss {F : ℝ → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Integrable F (gaussianReal 0 1) :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun _p => hC _)

private theorem integral_exp_mem (hf : Measurable f) (hK : ∀ y, |f y| ≤ K) (hm : 0 ≤ m) (y : ℝ) :
    Real.exp (-(m * K)) ≤ ∫ x, Real.exp (m * f (y + b * x)) ∂gaussianReal 0 1 ∧
      ∫ x, Real.exp (m * f (y + b * x)) ∂gaussianReal 0 1 ≤ Real.exp (m * K) := by
  have h1 : ∀ x, Real.exp (-(m * K)) ≤ Real.exp (m * f (y + b * x)) := fun x => by
    rw [Real.exp_le_exp]
    have := (abs_le.1 (hK (y + b * x))).1
    nlinarith
  have h2 : ∀ x, Real.exp (m * f (y + b * x)) ≤ Real.exp (m * K) := fun x => by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (abs_le.1 (hK (y + b * x))).2 hm
  have hi : Integrable (fun x => Real.exp (m * f (y + b * x))) (gaussianReal 0 1) :=
    integrable_gauss ((measurable_shift' hf b y).const_mul m).exp (C := Real.exp (m * K))
      fun x => by rw [abs_of_pos (Real.exp_pos _)]; exact h2 x
  constructor
  · have := integral_mono (integrable_const _) hi h1
    simpa using this
  · have := integral_mono hi (integrable_const _) h2
    simpa using this

private theorem abs_stp_le (hf : Measurable f) (hK : ∀ y, |f y| ≤ K) (hm : 0 ≤ m) (y : ℝ) :
    |stp b m f y| ≤ K := by
  unfold stp
  split_ifs with h0
  · refine (abs_integral_le_integral_abs).trans ?_
    have := integral_mono (integrable_gauss (measurable_shift' hf b y) fun x => hK _).abs
      (integrable_const K) fun x => hK (y + b * x)
    simpa using this
  · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
    obtain ⟨h1, h2⟩ := integral_exp_mem (b := b) hf hK hm y
    have hpos := (Real.exp_pos _).trans_le h1
    have h3 := Real.log_le_log (Real.exp_pos _) h1
    have h4 := Real.log_le_log hpos h2
    rw [Real.log_exp] at h3 h4
    rw [one_div, inv_mul_eq_div, abs_div, abs_of_pos hm', div_le_iff₀ hm', abs_le]
    constructor <;> linarith

/-- The tilting density has mean one. -/
private theorem integral_tilt (hf : Measurable f) (hK : ∀ y, |f y| ≤ K) (hm : 0 ≤ m) (y : ℝ) :
    ∫ x, Real.exp (m * (f (y + b * x) - stp b m f y)) ∂gaussianReal 0 1 = 1 := by
  by_cases h0 : m = 0
  · simp [h0]
  · have hpos := (Real.exp_pos _).trans_le (integral_exp_mem (b := b) hf hK hm y).1
    have h1 : m * stp b m f y =
        Real.log (∫ x, Real.exp (m * f (y + b * x)) ∂gaussianReal 0 1) := by
      rw [stp, ite_eq_right h0, ← mul_assoc, mul_one_div_cancel h0, one_mul]
    have h2 : ∀ x, Real.exp (m * (f (y + b * x) - stp b m f y)) = Real.exp (m * f (y + b * x)) *
        (∫ x, Real.exp (m * f (y + b * x)) ∂gaussianReal 0 1)⁻¹ := fun x => by
      rw [mul_sub, h1, Real.exp_sub, Real.exp_log hpos, div_eq_mul_inv]
    simp only [h2]
    rw [integral_mul_const, mul_inv_cancel₀ hpos.ne']

private theorem abs_dstp_le (hf : Measurable f) (hK : ∀ y, |f y| ≤ K) (hm : 0 ≤ m)
    (hg : Measurable g) (hB : ∀ y, |g y| ≤ B) (y : ℝ) : |dstp b m f g y| ≤ B := by
  unfold dstp
  have hE : ∀ x, Real.exp (m * (f (y + b * x) - stp b m f y)) ≤ Real.exp (m * (K + K)) :=
    fun x => by
      rw [Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ hm
      have h1 := (abs_le.1 (hK (y + b * x))).2
      have h2 := (abs_le.1 (abs_stp_le (b := b) hf hK hm y)).1
      linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hmE : Measurable fun x => Real.exp (m * (f (y + b * x) - stp b m f y)) :=
    (((measurable_shift' hf b y).sub_const _).const_mul m).exp
  have hiE : Integrable (fun x => Real.exp (m * (f (y
    + b * x) - stp b m f y))) (gaussianReal 0 1) :=
    integrable_gauss hmE fun x => by rw [abs_of_pos (Real.exp_pos _)]; exact hE x
  have hb : ∀ x, |g (y + b * x) * Real.exp (m * (f (y + b * x) - stp b m f y))| ≤
      B * Real.exp (m * (f (y + b * x) - stp b m f y)) := fun x => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
  have hi : Integrable (fun x => g (y + b * x) * Real.exp (m * (f (y + b * x) - stp b m f y)))
      (gaussianReal 0 1) :=
    (hiE.const_mul B).mono' ((measurable_shift' hg b y).mul hmE).aestronglyMeasurable
      (ae_of_all _ hb)
  refine (abs_integral_le_integral_abs).trans ((integral_mono hi.abs (hiE.const_mul B) hb).trans ?_)
  rw [integral_const_mul, integral_tilt hf hK hm, mul_one]

/-- The step operator is differentiable along smooth families. -/
private theorem hasDerivAt_stp {F G : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (mF : ∀ s ∈ U, Measurable (F s)) (mG : ∀ s ∈ U, Measurable (G s))
    (bF : ∀ s ∈ U, ∀ y, |F s y| ≤ K) (bG : ∀ s ∈ U, ∀ y, |G s y| ≤ B)
    (dF : ∀ s ∈ U, ∀ y, HasDerivAt (fun s => F s y) (G s y) s) (b : ℝ) (hm : 0 ≤ m) {s : ℝ}
    (hs : s ∈ U) (y : ℝ) :
    HasDerivAt (fun s => stp b m (F s) y) (dstp b m (F s) (G s) y) s := by
  have hev : ∀ᶠ s' in 𝓝 s, s' ∈ U := hU.mem_nhds hs
  by_cases h0 : m = 0
  · have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
      (F := fun s x => F s (y + b * x)) (F' := fun s x => G s (y + b * x)) (bound := fun _ => B)
      (hU.mem_nhds hs) (hev.mono fun s' hs' => (measurable_shift'
        (mF s' hs') b y).aestronglyMeasurable)
      (integrable_gauss (measurable_shift' (mF s hs) b y) fun x => bF s hs _)
      (measurable_shift' (mG s hs) b y).aestronglyMeasurable
      (ae_of_all _ fun x s' hs' => bG s' hs' _) (integrable_const _)
      (ae_of_all _ fun x s' hs' => dF s' hs' _)).2
    subst h0
    simpa [stp, dstp] using h1
  · set Z : ℝ → ℝ := fun s => ∫ x, Real.exp (m * F s (y + b * x)) ∂gaussianReal 0 1 with hZ
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (bF s hs 0)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (bG s hs 0)
    have hE : ∀ s' ∈ U, ∀ x,
      Real.exp (m * F s' (y + b * x)) ≤ Real.exp (m * K) := fun s' hs' x => by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (abs_le.1 (bF s' hs' _)).2 hm
    have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
      (F := fun s x => Real.exp (m * F s (y + b * x)))
      (F' := fun s x => Real.exp (m * F s (y + b * x)) * (m * G s (y + b * x)))
      (bound := fun _ => Real.exp (m * K) * (m * B))
      (hU.mem_nhds hs)
      (hev.mono fun s' hs' =>
        ((measurable_shift' (mF s' hs') b y).const_mul m).exp.aestronglyMeasurable)
      (integrable_gauss ((measurable_shift' (mF s hs) b y).const_mul m).exp fun x => by
        rw [abs_of_pos (Real.exp_pos _)]; exact hE s hs x)
      (((measurable_shift' (mF s hs) b y).const_mul m).exp.mul
        ((measurable_shift' (mG s hs) b y).const_mul m)).aestronglyMeasurable
      (ae_of_all _ fun x s' hs' => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hm]
        exact mul_le_mul (hE s' hs' x) (mul_le_mul_of_nonneg_left (bG s' hs' _) hm)
          (by positivity) (Real.exp_pos _).le) (integrable_const _)
      (ae_of_all _ fun x s' hs' => ((dF s' hs' _).const_mul m).exp)).2
    have hpos : 0 < Z s := (Real.exp_pos _).trans_le (integral_exp_mem (b := b) (mF s hs) (bF s hs)
      hm y).1
    have h2 := (h1.log hpos.ne').const_mul (1 / m)
    have h3 : (fun s => stp b m (F s) y) = fun s => 1 / m * Real.log (Z s) := by
      funext s'
      rw [stp, ite_eq_right h0]
    rw [h3]
    refine h2.congr_deriv ?_
    have h4 : m * stp b m (F s) y = Real.log (Z s) := by
      rw [stp, ite_eq_right h0, ← mul_assoc, mul_one_div_cancel h0, one_mul]
    have h5 : ∀ x, G s (y + b * x) * Real.exp (m * (F s (y + b * x) - stp b m (F s) y)) =
        (1 / m * (Z s)⁻¹) * (Real.exp (m * F s (y + b * x)) * (m * G s (y + b * x))) := fun x => by
      rw [mul_sub, h4, Real.exp_sub, Real.exp_log hpos]
      field_simp
    unfold dstp
    simp only [h5]
    rw [integral_const_mul, div_eq_mul_inv]
    ring

end Step

/-- The level functions of the recursion that starts from `f`, counted from the top. -/
private noncomputable def lvl (b : ℝ) (m : ℕ → ℝ) (k : ℕ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | r + 1 => stp b (m (k - r)) (lvl b m k f r)

/-- The derivatives of the level functions, counted from the top. -/
private noncomputable def dlvl (b : ℝ) (m : ℕ → ℝ) (k : ℕ) (f g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => g
  | r + 1 => dstp b (m (k - r)) (lvl b m k f r) (dlvl b m k f g r)

section Tower

variable {b K B : ℝ} {m : ℕ → ℝ} {k : ℕ}

private theorem tower {F G : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (mF : ∀ s ∈ U, Measurable (F s)) (mG : ∀ s ∈ U, Measurable (G s))
    (bF : ∀ s ∈ U, ∀ y, |F s y| ≤ K) (bG : ∀ s ∈ U, ∀ y, |G s y| ≤ B)
    (dF : ∀ s ∈ U, ∀ y, HasDerivAt (fun s => F s y) (G s y) s) (hm : ∀ j, 0 ≤ m j) (r : ℕ) :
    ∀ s ∈ U, Measurable (lvl b m k (F s) r) ∧ Measurable (dlvl b m k (F s) (G s) r) ∧
      (∀ y, |lvl b m k (F s) r y| ≤ K) ∧ (∀ y, |dlvl b m k (F s) (G s) r y| ≤ B) ∧
      ∀ y, HasDerivAt (fun s => lvl b m k (F s) r y) (dlvl b m k (F s) (G s) r y) s := by
  induction r with
  | zero => exact fun s hs => ⟨mF s hs, mG s hs, bF s hs, bG s hs, dF s hs⟩
  | succ r ih =>
    intro s hs
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih s hs
    exact ⟨measurable_stp h1 _ _, measurable_dstp h1 h2 _ _, abs_stp_le h1 h3 (hm _),
      abs_dstp_le h1 h3 (hm _) h2 h4, hasDerivAt_stp hU (fun s hs => (ih s hs).1)
        (fun s hs => (ih s hs).2.1) (fun s hs => (ih s hs).2.2.1) (fun s hs => (ih s hs).2.2.2.1)
        (fun s hs => (ih s hs).2.2.2.2) b (hm _) hs⟩

/-- The interval of parameters. -/
private noncomputable def UU (B : ℝ) : Set ℝ := Set.Ioo (-(1 / (2 * (B + 1)))) 2

private theorem UU_open (B : ℝ) : IsOpen (UU B) := isOpen_Ioo

private theorem Icc_subset_UU (hB : 0 ≤ B) : Set.Icc (0 : ℝ) 1 ⊆ UU B := fun s hs =>
  ⟨lt_of_lt_of_le (neg_neg_of_pos (by positivity)) hs.1, hs.2.trans_lt (by norm_num)⟩

private theorem half_le {x s : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) (hs : s ∈ UU B) :
    1 / 2 ≤ 1 + s * x := by
  have hB : 0 ≤ B := hx.trans hxB
  have h1 := hs.1
  have h2 : 1 / (2 * (B + 1)) * x ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  nlinarith

/-- The top functions `log (1 + s X)` and `X / (1 + s X)`. -/
private theorem top_facts {X : ℝ → ℝ} (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) :
    (∀ s ∈ UU B, Measurable fun y => Real.log (1 + s * X y)) ∧
    (∀ s ∈ UU B, Measurable fun y => X y / (1 + s * X y)) ∧
    (∀ s ∈ UU B, ∀ y, |Real.log (1 + s * X y)| ≤ 1 + 2 * B) ∧
    (∀ s ∈ UU B, ∀ y, |X y / (1 + s * X y)| ≤ 2 * B) ∧
    (∀ s ∈ UU B, ∀ y, HasDerivAt (fun s => Real.log (1 + s * X y)) (X y / (1 + s * X y)) s) ∧
    ∀ s ∈ UU B, ∀ y, HasDerivAt (fun s => X y / (1 + s * X y)) (-(X y / (1 + s * X y)) ^ 2) s := by
  have hd : ∀ s y, HasDerivAt (fun s => 1 + s * X y) (X y) s := fun s y => by
    simpa using ((hasDerivAt_id s).mul_const (X y)).const_add 1
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  refine ⟨fun s _ => Real.measurable_log.comp ((hX.const_mul s).const_add 1),
    fun s _ => hX.div ((hX.const_mul s).const_add 1), fun s hs y => ?_, fun s hs y => ?_,
    fun s hs y => ?_, fun s hs y => ?_⟩
  · have h1 := half_le (h0 y) (hB y) hs
    have hpos : 0 < 1 + s * X y := by linarith
    have h2 := Real.log_le_sub_one_of_pos hpos
    have h3 := Real.one_sub_inv_le_log_of_pos hpos
    have h4 : (1 + s * X y)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; linarith
    have h5 : s * X y ≤ 2 * B := by
      have := hs.2.le
      nlinarith [h0 y, hB y]
    rw [abs_le]
    constructor <;> linarith
  · have h1 := half_le (h0 y) (hB y) hs
    have hpos : 0 < 1 + s * X y := by linarith
    rw [abs_of_nonneg (div_nonneg (h0 y) hpos.le), div_le_iff₀ hpos]
    nlinarith [hB y]
  · have h1 := half_le (h0 y) (hB y) hs
    exact (hd s y).log (by linarith)
  · have h1 := half_le (h0 y) (hB y) hs
    have hne : 1 + s * X y ≠ 0 := by linarith
    refine ((hasDerivAt_const s (X y)).div (hd s y) hne).congr_deriv ?_
    field_simp
    ring

/-- The cascade that starts from the top function `log (1 + s X)`. -/
private noncomputable def casP (k : ℕ) (m : ℕ → ℝ) (b h : ℝ) (X : ℝ → ℝ) : Par where
  k := k
  m := m
  b := b
  h := h
  Φ := fun j s => lvl b m k (fun y => Real.log (1 + s * X y)) (k - j)
  Ψ := fun j s => dlvl b m k (fun y => Real.log (1 + s * X y)) (fun y => X y / (1
    + s * X y)) (k - j)

private theorem casc_casP {X : ℝ → ℝ} (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B)
    (hm0 : ∀ j, 0 ≤ m j) (hm1 : ∀ j, m j ≤ 1) (h : ℝ) :
    Casc (casP k m b h X) (1 + 2 * B) (2 * B) (UU B) := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := top_facts hX h0 hB
  have ht := tower (b := b) (m := m) (k := k) (UU_open B) t1 t2 t3 t4 t5 hm0
  refine ⟨fun j _ s hs => (ht (k - j) s hs).1, fun j _ s hs => (ht (k - j) s hs).2.1,
    fun j _ s hs => (ht (k - j) s hs).2.2.1, fun j _ s hs => (ht (k - j) s hs).2.2.2.1,
    fun j _ s hs => (ht (k - j) s hs).2.2.2.2, fun s hs y => ?_, fun j hj s hs y => ?_, hm0, hm1⟩
  · simp only [casP, Nat.sub_self, dlvl]
    exact t6 s hs y
  · have hj' : j < k := hj
    simp only [casP]
    rw [show k - j = k - (j + 1) + 1 by omega]
    simp only [dlvl, lvl, dstp]
    rw [show k - (k - (j + 1)) = j + 1 by omega]

end Tower

/-! ### Removing the truncation -/

section Truncation

variable {b m : ℝ}

private theorem integrable_exp_mul_abs_gauss (c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) c).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change _ ≤ Real.exp (c * x) + Real.exp (-c * x)
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · linarith [Real.exp_pos (-c * x)]
  · rw [mul_neg, ← neg_mul]
    linarith [Real.exp_pos (c * x)]

private theorem integrable_abs_gauss : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := by
  refine (integrable_exp_mul_abs_gauss 1).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_abs, one_mul]
  linarith [Real.add_one_le_exp |x|]

/-- The step operator is continuous along pointwise limits of nonnegative measurable functions
satisfying a uniform bound `Fᵢ(y) ≤ |y| + C`. -/
private theorem tendsto_stp {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ i, Measurable (F i)) {C : ℝ}
    (h0 : ∀ i y, 0 ≤ F i y) (hC : ∀ i y, F i y ≤ |y| + C)
    (hlim : ∀ y, Tendsto (fun i => F i y) atTop (𝓝 (f y))) (b : ℝ) (hm : 0 ≤ m) :
    (∃ C', ∀ i y, 0 ≤ stp b m (F i) y ∧ stp b m (F i) y ≤ |y| + C') ∧
      ∀ y, Tendsto (fun i => stp b m (F i) y) atTop (𝓝 (stp b m f y)) := by
  have hb : ∀ i y x, F i (y + b * x) ≤ |y| + C + |b| * |x| := fun i y x => by
    refine (hC i _).trans ?_
    have := abs_add_le y (b * x)
    rw [abs_mul] at this
    linarith
  by_cases hm0 : m = 0
  · have hi : ∀ y, Integrable (fun x => |y| + C + |b| * |x|) (gaussianReal 0 1) := fun y =>
      (integrable_const _).add (integrable_abs_gauss.const_mul _)
    have hiF : ∀ i y, Integrable (fun x => F i (y + b * x)) (gaussianReal 0 1) := fun i y =>
      (hi y).mono' (measurable_shift' (hF i) b y).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 i _)]; exact hb i y x)
    refine ⟨⟨C + |b| * ∫ x, |x| ∂gaussianReal 0 1, fun i y => ?_⟩, fun y => ?_⟩
    · rw [stp, ite_eq_left hm0]
      refine ⟨integral_nonneg fun x => h0 i _, (integral_mono (hiF i y) (hi y) (hb i y)).trans ?_⟩
      rw [integral_add (integrable_const _) (integrable_abs_gauss.const_mul _), integral_const_mul]
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    · simp only [stp, ite_eq_left hm0]
      exact tendsto_integral_of_dominated_convergence _
        (fun i => (measurable_shift' (hF i) b y).aestronglyMeasurable) (hi y)
        (fun i => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h0 i _)]; exact hb i y x)
        (ae_of_all _ fun x => hlim _)
  · have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
    have hbe : ∀ i y x, Real.exp (m * F i (y + b * x)) ≤
        Real.exp (m * (|y| + C)) * Real.exp (m * |b| * |x|) := fun i y x => by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left (hb i y x) hm
      linarith
    have hi : ∀ y, Integrable (fun x => Real.exp (m * (|y| + C)) * Real.exp (m * |b| * |x|))
        (gaussianReal 0 1) := fun y => (integrable_exp_mul_abs_gauss _).const_mul _
    have hme : ∀ i y, Measurable fun x => Real.exp (m * F i (y + b * x)) := fun i y =>
      ((measurable_shift' (hF i) b y).const_mul m).exp
    have hiF : ∀ i y, Integrable (fun x => Real.exp (m * F i (y + b * x))) (gaussianReal 0 1) :=
      fun i y => (hi y).mono' (hme i y).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hbe i y x)
    have h1 : ∀ i y, 1 ≤ ∫ x, Real.exp (m * F i (y + b * x)) ∂gaussianReal 0 1 := fun i y => by
      have := integral_mono (integrable_const (1 : ℝ)) (hiF i y) fun x =>
        Real.one_le_exp (mul_nonneg hm (h0 i _))
      simpa using this
    have hlimI : ∀ y, Tendsto (fun i => ∫ x, Real.exp (m * F i (y + b * x)) ∂gaussianReal 0 1)
        atTop (𝓝 (∫ x, Real.exp (m * f (y + b * x)) ∂gaussianReal 0 1)) := fun y =>
      tendsto_integral_of_dominated_convergence _ (fun i => (hme i y).aestronglyMeasurable) (hi y)
        (fun i => ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hbe i y x)
        (ae_of_all _ fun x => (Real.continuous_exp.tendsto _).comp ((hlim _).const_mul m))
    set E := ∫ x, Real.exp (m * |b| * |x|) ∂gaussianReal 0 1 with hE
    have hE1 : 1 ≤ E := by
      have := integral_mono (integrable_const (1 : ℝ)) (integrable_exp_mul_abs_gauss (m * |b|))
        fun x => Real.one_le_exp (by positivity)
      simpa using this
    refine ⟨⟨C + 1 / m * Real.log E, fun i y => ?_⟩, fun y => ?_⟩
    · rw [stp, ite_eq_right hm0]
      refine ⟨mul_nonneg (by positivity) (Real.log_nonneg (h1 i y)), ?_⟩
      have h2 : ∫ x, Real.exp (m * F i (y + b * x)) ∂gaussianReal 0 1 ≤
          Real.exp (m * (|y| + C)) * E := by
        rw [hE, ← integral_const_mul]
        exact integral_mono (hiF i y) (hi y) (hbe i y)
      have h3 := Real.log_le_log (by linarith [h1 i y]) h2
      rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / m)
      have h5 : 1 / m * (m * (|y| + C) + Real.log E) = |y| + (C + 1 / m * Real.log E) := by
        field_simp
        ring
      linarith
    · simp only [stp, ite_eq_right hm0]
      refine Tendsto.const_mul _ (((Real.continuousAt_log ?_).tendsto).comp (hlimI y))
      exact (lt_of_lt_of_le one_pos (ge_of_tendsto' (hlimI y) fun i => h1 i y)).ne'

/-- The recursion is continuous along pointwise limits of nonnegative measurable functions
satisfying a uniform bound `Fᵢ(y) ≤ |y| + C`. -/
private theorem tendsto_lvl {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hF : ∀ i, Measurable (F i)) {C : ℝ}
    (h0 : ∀ i y, 0 ≤ F i y) (hC : ∀ i y, F i y ≤ |y| + C)
    (hlim : ∀ y, Tendsto (fun i => F i y) atTop (𝓝 (f y))) (b : ℝ) {m : ℕ → ℝ} (hm : ∀ j, 0 ≤ m j)
    (k r : ℕ) : (∃ C', ∀ i y, 0 ≤ lvl b m k (F i) r y ∧ lvl b m k (F i) r y ≤ |y| + C') ∧
      (∀ i, Measurable (lvl b m k (F i) r)) ∧
      ∀ y, Tendsto (fun i => lvl b m k (F i) r y) atTop (𝓝 (lvl b m k f r y)) := by
  induction r with
  | zero => exact ⟨⟨C, fun i y => ⟨h0 i y, hC i y⟩⟩, hF, hlim⟩
  | succ r ih =>
    obtain ⟨⟨C', h1⟩, h2, h3⟩ := ih
    have h4 := tendsto_stp h2 (fun i y => (h1 i y).1) (fun i y => (h1 i y).2) h3 b (hm (k - r))
    exact ⟨h4.1, fun i => measurable_stp (h2 i) _ _, h4.2⟩

end Truncation

/-! ### Averages over the overlap array and the noise -/

/-- The discretized levels of an array: `⌊k * R i j⌋₊` (clipping negative entries to `0`). -/
private noncomputable def levR (k : ℕ) (R : Arr) (i j : ℕ) : ℕ := ⌊(k : ℝ) * (R i j : ℝ)⌋₊

/-- The average of a function of the levels and the noise. -/
private noncomputable def av (μ : Measure Arr) (k : ℕ) (G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ) : ℝ :=
  ∫ R, ∫ η, G (levR k R) η ∂noise ∂μ

/-- Bounded measurable functions that depend only on the levels between the first `n` points. -/
private structure Nice (n : ℕ) (C : ℝ) (G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ) : Prop where
  meas : ∀ L, Measurable (G L)
  bdd : ∀ L η, |G L η| ≤ C
  loc : ∀ L L' : ℕ → ℕ → ℕ, (∀ i < n, ∀ j < n, L i j = L' i j) → G L = G L'

section Averages

variable {μ : Measure Arr} {k n : ℕ} {C : ℝ}

private theorem GGArray.lev [IsProbabilityMeasure μ] (h : GGArray μ) (k : ℕ) :
    ∀ᵐ R ∂μ, Lev k (levR k R) := by
  filter_upwards [h.symm, h.diag, h.ultrametric] with R h1 h2 h3
  refine ⟨fun i j => by rw [levR, levR, h1 i j], fun i => by rw [levR, h2, mul_one,
    Nat.floor_natCast],
    fun i j l => ?_⟩
  have h4 := h3 i j l
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases le_total (R i j : ℝ) (R j l) with h5 | h5
  · rw [min_eq_left h5] at h4
    exact (min_le_left _ _).trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_left h4 hk))
  · rw [min_eq_right h5] at h4
    exact (min_le_right _ _).trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_left h4 hk))

/-- Functions of finitely many levels are measurable functions of the array. -/
private theorem measurable_comp_levR (k n : ℕ) {Q : (ℕ → ℕ → ℕ) → ℝ}
    (hQ : ∀ L L' : ℕ → ℕ → ℕ, (∀ i < n, ∀ j < n, L i j = L' i j) → Q L = Q L') :
    Measurable fun R => Q (levR k R) := by
  set e : (Fin n → Fin n → ℕ) → ℕ → ℕ → ℕ := fun x i j =>
    if h : i < n ∧ j < n then x ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 with he
  have h1 : (fun R => Q (levR k R)) =
      (fun x => Q (e x)) ∘ fun R (i j : Fin n) => levR k R i j := by
    funext R
    refine hQ _ _ fun i hi j hj => ?_
    simp [he, hi, hj]
  rw [h1]
  refine (Measurable.of_discrete (f := fun x => Q (e x))).comp ?_
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
  exact Nat.measurable_floor.comp ((measurable_entry i j).const_mul _)

private theorem Nice.measurable {G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ} (h : Nice n C G) (k : ℕ) :
    Measurable fun R => ∫ η, G (levR k R) η ∂noise :=
  measurable_comp_levR k n (Q := fun L => ∫ η, G L η ∂noise) fun L L' hL => by rw [h.loc L L' hL]

private theorem Nice.integrable_noise {G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ} (h : Nice n C G)
    (L : ℕ → ℕ → ℕ) : Integrable (G L) noise := LowerBound.integrable_noise (h.meas L) (h.bdd L)

private theorem Nice.abs_integral_le {G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ} (h : Nice n C G)
    (L : ℕ → ℕ → ℕ) : |∫ η, G L η ∂noise| ≤ C := by
  refine abs_integral_le_integral_abs.trans ?_
  have := integral_mono (h.integrable_noise L).abs (integrable_const C) (h.bdd L)
  simpa using this

private theorem Nice.integrable [IsProbabilityMeasure μ] {G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ}
    (h : Nice n C G) (k : ℕ) : Integrable (fun R => ∫ η, G (levR k R) η ∂noise) μ :=
  Integrable.of_bound (h.measurable k).aestronglyMeasurable C
    (ae_of_all _ fun _R => h.abs_integral_le _)

private theorem Nice.abs_av_le [IsProbabilityMeasure μ] {G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ}
    (h : Nice n C G) (k : ℕ) : |av μ k G| ≤ C := by
  refine abs_integral_le_integral_abs.trans ?_
  have := integral_mono (h.integrable (μ := μ) k).abs (integrable_const C)
    fun R => h.abs_integral_le _
  simpa using this

/-- Averages are differentiable along smooth bounded families. -/
private theorem hasDerivAt_av [IsProbabilityMeasure μ] {U : Set ℝ} (hU : IsOpen U)
    {G G' : ℝ → (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ} {C' : ℝ} (hG : ∀ s ∈ U, Nice n C (G s))
    (hG' : ∀ s ∈ U, Nice n C' (G' s))
    (hd : ∀ s ∈ U, ∀ L η, HasDerivAt (fun s => G s L η) (G' s L η) s) (k : ℕ) {s : ℝ}
    (hs : s ∈ U) : HasDerivAt (fun s => av μ k (G s)) (av μ k (G' s)) s := by
  have h1 : ∀ s ∈ U, ∀ L, HasDerivAt (fun s => ∫ η, G s L η ∂noise) (∫ η, G' s L η ∂noise) s := by
    intro s hs L
    have hev : ∀ᶠ s' in 𝓝 s, s' ∈ U := hU.mem_nhds hs
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := noise)
      (F := fun s η => G s L η) (F' := fun s η => G' s L η) (bound := fun _ => C')
      (hU.mem_nhds hs) (hev.mono fun s' hs' => ((hG s' hs').meas L).aestronglyMeasurable)
      ((hG s hs).integrable_noise L) ((hG' s hs).meas L).aestronglyMeasurable
      (ae_of_all _ fun x s' hs' => (hG' s' hs').bdd L x) (integrable_const _)
      (ae_of_all _ fun x s' hs' => hd s' hs' L x)).2
  have hev : ∀ᶠ s' in 𝓝 s, s' ∈ U := hU.mem_nhds hs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun s R => ∫ η, G s (levR k R) η ∂noise) (F' := fun s R => ∫ η, G' s (levR k R) η ∂noise)
    (bound := fun _ => C')
    (hU.mem_nhds hs) (hev.mono fun s' hs' => ((hG s' hs').measurable k).aestronglyMeasurable)
    ((hG s hs).integrable k) ((hG' s hs).measurable k).aestronglyMeasurable
    (ae_of_all _ fun x s' hs' => (hG' s' hs').abs_integral_le _) (integrable_const _)
    (ae_of_all _ fun x s' hs' => h1 s' hs' _)).2

end Averages

/-! ### The hierarchy of the cascade -/

/-- The logarithmic derivative of the factor of the point `l`. -/
private noncomputable def Par.lder (P : Par) (L : ℕ → ℕ → ℕ) (s : ℝ) (η : ℕ × ℕ → ℝ) (l : ℕ) : ℝ :=
  -P.Ψ P.k s (P.f L η l P.k) + ∑ i ∈ Finset.range P.k, P.m (i + 1) * P.del L s η l i

section CascadeDeriv

variable {P : Par} {K B : ℝ} {U : Set ℝ} {L L' : ℕ → ℕ → ℕ} {s : ℝ}

private theorem Casc.hasDerivAt_fac (h : Casc P K B U) (hs : s ∈ U) (L : ℕ → ℕ → ℕ)
    (η : ℕ × ℕ → ℝ) (l : ℕ) :
    HasDerivAt (fun s => P.fac L s η l) (P.fac L s η l * P.lder L s η l) s := by
  have h1 : ∀ i ∈ Finset.range P.k, HasDerivAt (fun s => P.wgt L s η l i)
      (P.wgt L s η l i * (P.m (i + 1) * P.del L s η l i)) s := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    by_cases hr : rep L (i + 1) l = l
    · simp only [Par.wgt, Par.del, ite_eq_left hr]
      exact (((h.dΦ _ hi' s hs _).sub (h.dΦ _ hi'.le s hs _)).const_mul _).exp
    · simp only [Par.wgt, Par.del, ite_eq_right hr, mul_zero]
      exact hasDerivAt_const _ _
  have h2 := (h.dtop s hs (P.f L η l P.k)).mul (hasDerivAt_prod_log (Finset.range P.k) h1)
  refine h2.congr_deriv ?_
  unfold Par.fac Par.lder
  ring

private theorem Casc.hasDerivAt_bse (h : Casc P K B U) (hs : s ∈ U) (L : ℕ → ℕ → ℕ) (n : ℕ)
    (η : ℕ × ℕ → ℝ) : HasDerivAt (fun s => P.bse L s n η)
      (P.bse L s n η * ∑ l ∈ Finset.range n, P.lder L s η l) s :=
  hasDerivAt_prod_log (Finset.range n) fun l _ => h.hasDerivAt_fac hs L η l

private theorem Par.f_local (P : Par) {n : ℕ} (hL : ∀ i < n, ∀ j < n, L i j = L' i j)
    (η : ℕ × ℕ → ℝ) {l : ℕ} (hl : l < n) (j : ℕ) : P.f L η l j = P.f L' η l j :=
  fld_local (fun i hi => hL i (by omega) l hl) _ _ η j

private theorem Par.rep_local' {n : ℕ} (hL : ∀ i < n, ∀ j < n, L i j = L' i j) {l : ℕ} (hl : l < n)
    (j : ℕ) : rep L j l = rep L' j l := rep_local (fun i hi => hL i (by omega) l hl) j

private theorem Par.bse_local (P : Par) {n : ℕ} (hL : ∀ i < n, ∀ j < n, L i j = L' i j) (s : ℝ) :
    P.bse L s n = P.bse L' s n := by
  funext η
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  simp only [Par.fac, Par.wgt, P.f_local hL η hl', Par.rep_local' hL hl']

private theorem Par.del_local (P : Par) {n : ℕ} (hL : ∀ i < n, ∀ j < n, L i j = L' i j) (s : ℝ)
    (η : ℕ × ℕ → ℝ) {l : ℕ} (hl : l < n) (i : ℕ) : P.del L s η l i = P.del L' s η l i := by
  simp only [Par.del, Par.inc, P.f_local hL η hl, Par.rep_local' hL hl]

private theorem Casc.nice_bse (h : Casc P K B U) (hs : s ∈ U) (n : ℕ) :
    Nice n ((B * Real.exp (2 * K) ^ P.k) ^ n) fun L => P.bse L s n :=
  ⟨fun L => h.measurable_bse hs L n, fun L η => h.abs_bse_le hs L n η,
    fun _ _ hL => P.bse_local hL s⟩

private theorem Casc.nice_bse_del (h : Casc P K B U) (hs : s ∈ U) {n l i : ℕ} (hl : l < n)
    (hi : i < P.k) : Nice n ((B * Real.exp (2 * K) ^ P.k) ^ n * (B + B))
      fun L η => P.bse L s n η * P.del L s η l i := by
  refine ⟨fun L => (h.measurable_bse hs L n).mul (h.measurable_del hs hi L l), fun L η => ?_,
    fun L L' hL => ?_⟩
  · have := h.B_nonneg hs
    rw [abs_mul]
    exact mul_le_mul (h.abs_bse_le hs L n η) (h.abs_del_le hs hi L η l) (abs_nonneg _)
      (by positivity)
  · funext η
    rw [P.bse_local hL s, P.del_local hL s η hl]

private theorem Casc.abs_lder_le (h : Casc P K B U) (hs : s ∈ U) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ)
    (l : ℕ) : |P.lder L s η l| ≤ B + P.k * (B + B) := by
  have hB := h.B_nonneg hs
  unfold Par.lder
  refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact h.bΨ _ le_rfl s hs _) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i ∈ Finset.range P.k, (B + B) := Finset.sum_le_sum fun i hi => by
        rw [abs_mul, abs_of_nonneg (h.m0 _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (h.m1 _)).trans
          (h.abs_del_le hs (Finset.mem_range.1 hi) L η l)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem Casc.nice_bse_lder (h : Casc P K B U) (hs : s ∈ U) (n : ℕ) :
    Nice n ((B * Real.exp (2 * K) ^ P.k) ^ n * (n * (B + P.k * (B + B))))
      fun L η => P.bse L s n η * ∑ l ∈ Finset.range n, P.lder L s η l := by
  refine ⟨fun L => (h.measurable_bse hs L n).mul (Finset.measurable_sum _ fun l _ => ?_),
    fun L η => ?_, fun L L' hL => ?_⟩
  · unfold Par.lder
    exact ((h.mΨ _ le_rfl s hs).comp (P.measurable_f L l _)).neg.add
      (Finset.measurable_sum _ fun i hi =>
        (h.measurable_del hs (Finset.mem_range.1 hi) L l).const_mul _)
  · have hB := h.B_nonneg hs
    rw [abs_mul]
    refine mul_le_mul (h.abs_bse_le hs L n η) ?_ (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _l ∈ Finset.range n, (B + P.k * (B + B)) :=
          Finset.sum_le_sum fun l _ => h.abs_lder_le hs L η l
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · funext η
    rw [P.bse_local hL s]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    simp only [Par.lder, P.f_local hL η hl', P.del_local hL s η hl']

/-- The averages of the products of the factors. -/
private noncomputable def VV (P : Par) (μ : Measure Arr) (n : ℕ) (s : ℝ) : ℝ :=
  av μ P.k fun L => P.bse L s n

private theorem le_levR_iff {k : ℕ} (hk : 0 < k) (R : Arr) (i l l' : ℕ) :
    i + 1 ≤ levR k R l l' ↔ (R l l' : ℝ) ∈ Set.Ici (((i + 1 : ℕ) : ℝ) / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [levR, Nat.le_floor_iff' (Nat.succ_ne_zero i), Set.mem_Ici, div_le_iff₀ hk', mul_comm]

/-- The Ghirlanda–Guerra identities for functions of the levels. -/
private theorem GGArray.gg_lev {μ : Measure Arr} [IsProbabilityMeasure μ] (h : GGArray μ) {k : ℕ}
    (hk : 0 < k) {n p i : ℕ} (hp : p < n) (hi : i < k) {C : ℝ}
    {G : (ℕ → ℕ → ℕ) → (ℕ × ℕ → ℝ) → ℝ} (hG : Nice n C G) :
    (n : ℝ) * ∫ R, (if i + 1 ≤ levR k R p n then (1 : ℝ) else 0) *
      ∫ η, G (levR k R) η ∂noise ∂μ =
      ∑ l ∈ Finset.range n, ∫ R, (if i + 1 ≤ levR k R p l then (1 : ℝ) else 0) *
        ∫ η, G (levR k R) η ∂noise ∂μ - mpar μ k (i + 1) * av μ k G := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ∀ R l, (if i + 1 ≤ levR k R p l then (1 : ℝ) else 0) =
      ind (Set.Ici (((i + 1 : ℕ) : ℝ) / k)) (R p l) := by
    intro R l
    by_cases h2 : i + 1 ≤ levR k R p l
    · rw [ite_eq_left h2, ind_of_mem ((le_levR_iff hk R i p l).1 h2)]
    · rw [ite_eq_right h2, ind_of_notMem (mt (le_levR_iff hk R i p l).2 h2)]
  have h2 := h.gg n p hp (fun R => ∫ η, G (levR k R) η ∂noise) (hG.measurable k)
    ⟨C, fun R => hG.abs_integral_le _⟩ (fun R R' hR => by
      have h3 : G (levR k R) = G (levR k R') := hG.loc _ _ fun i hi j hj => by
        rw [levR, levR, hR i hi j hj]
      simp only [h3]) (Set.Ici (((i + 1 : ℕ) : ℝ) / k)) measurableSet_Ici
  have h3 : μ.real {R | (R 0 1 : ℝ) ∈ Set.Ici (((i + 1 : ℕ) : ℝ) / k)} = 1 - mpar μ k (i + 1) := by
    have h4 : {R : Arr | (R 0 1 : ℝ) ∈ Set.Ici (((i + 1 : ℕ) : ℝ) / k)} =
        {R : Arr | (R 0 1 : ℝ) ∈ Set.Iio (((i + 1 : ℕ) : ℝ) / k)}ᶜ := by
      ext R
      simp
    have h5 : MeasurableSet {R : Arr | (R 0 1 : ℝ) ∈ Set.Iio (((i + 1 : ℕ) : ℝ) / k)} :=
      measurable_entry 0 1 measurableSet_Iio
    rw [h4, probReal_compl_eq_one_sub h5, mpar]
  have h5 : ∫ R, ind (Set.Ici (((i + 1 : ℕ) : ℝ) / k)) (R p p) * ∫ η, G (levR k R) η ∂noise ∂μ =
      av μ k G := by
    refine integral_congr_ae ?_
    filter_upwards [h.diag] with R hR
    rw [hR, ind_of_mem, one_mul]
    rw [Set.mem_Ici, div_le_one hk']
    exact_mod_cast hi
  simp only [h1]
  have h6 : ∀ l, ∫ R, ind (Set.Ici (((i + 1 : ℕ) : ℝ) / k)) (R p l) *
      ∫ η, G (levR k R) η ∂noise ∂μ = ∫ R, (∫ η, G (levR k R) η ∂noise) *
        ind (Set.Ici (((i + 1 : ℕ) : ℝ) / k)) (R p l) ∂μ := fun l =>
    integral_congr_ae (ae_of_all _ fun R => mul_comm _ _)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hp), h5]
  simp only [h6]
  rw [h2, h3]
  unfold av
  ring

/-- **The hierarchy of the cascade.** -/
private theorem Casc.hasDerivAt_VV {μ : Measure Arr} [IsProbabilityMeasure μ] (hμ : GGArray μ)
    (h : Casc P K B U) (hU : IsOpen U) (hk : 0 < P.k) (hm :
      ∀ i < P.k, P.m (i + 1) = mpar μ P.k (i + 1))
    (n : ℕ) (hs : s ∈ U) : HasDerivAt (VV P μ n) (-(n : ℝ) * VV P μ (n + 1) s) s := by
  refine (hasDerivAt_av hU (fun s hs => h.nice_bse hs n) (fun s hs => h.nice_bse_lder hs n)
    (fun s hs L η => h.hasDerivAt_bse hs L n η) P.k hs).congr_deriv ?_
  set q0 : Arr → ℝ := fun R => ∫ η, P.bse (levR P.k R) s n η ∂noise with hq0
  set q : ℕ → ℕ → Arr → ℝ := fun i l R =>
    ∫ η, P.bse (levR P.k R) s n η * P.del (levR P.k R) s η l i ∂noise with hq
  have i0 : Integrable q0 μ := (h.nice_bse hs n).integrable P.k
  have iq : ∀ i < P.k, ∀ l < n, Integrable (q i l) μ := fun i hi l hl =>
    (h.nice_bse_del hs hl hi).integrable P.k
  have iq' : ∀ i < P.k, ∀ l < n, ∀ l', Integrable (fun R =>
      (if i + 1 ≤ levR P.k R l l' then (1 : ℝ) else 0) * q i l R) μ := by
    intro i hi l hl l'
    refine (iq i hi l hl).bdd_mul (c := 1) ?_ (ae_of_all _ fun R => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      simp only [le_levR_iff hk]
      exact measurable_entry l l' measurableSet_Ici
    · split_ifs <;> simp
  -- the next average
  have e1 : VV P μ (n + 1) s = P.Ψ 0 s P.h * ∫ R, q0 R ∂μ + ∑ i ∈ Finset.range P.k,
      ∑ l ∈ Finset.range n, ∫ R, (if i + 1 ≤ levR P.k R l n then (1 : ℝ) else 0) * q i l R ∂μ := by
    have h1 : VV P μ (n + 1) s = ∫ R, (P.Ψ 0 s P.h * q0 R + ∑ i ∈ Finset.range P.k,
        ∑ l ∈ Finset.range n, (if i + 1 ≤ levR P.k R l n then (1 : ℝ) else 0) * q i l R) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hμ.lev P.k] with R hR
      exact h.integral_bse_succ hs hR n
    rw [h1, integral_add (i0.const_mul _) (integrable_finsetSum _ fun i hi =>
      integrable_finsetSum _ fun l hl => iq' i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl) n),
      integral_const_mul, integral_finsetSum _ fun i hi => integrable_finsetSum _ fun l hl =>
        iq' i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl) n]
    congr 1
    exact Finset.sum_congr rfl fun i hi => integral_finsetSum _ fun l hl =>
      iq' i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl) n
  -- the derivative
  have e2 : av μ P.k (fun L η => P.bse L s n η * ∑ l ∈ Finset.range n, P.lder L s η l) =
      -(n * P.Ψ 0 s P.h * ∫ R, q0 R ∂μ + ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n,
        (∑ l' ∈ Finset.range n, ∫ R, (if i + 1 ≤ levR P.k R l l' then (1 : ℝ) else 0) * q i l R ∂μ -
          P.m (i + 1) * ∫ R, q i l R ∂μ)) := by
    have h1 : av μ P.k (fun L η => P.bse L s n η * ∑ l ∈ Finset.range n, P.lder L s η l) =
        ∫ R, -(n * P.Ψ 0 s P.h * q0 R + ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n,
          (∑ l' ∈ Finset.range n, (if i + 1 ≤ levR P.k R l l' then (1 : ℝ) else 0) * q i l R -
            P.m (i + 1) * q i l R)) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hμ.lev P.k] with R hR
      set L := levR P.k R with hL
      have h2 : ∀ η, P.bse L s n η * ∑ l ∈ Finset.range n, P.lder L s η l =
          -(n * P.Ψ 0 s P.h * P.bse L s n η + ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n,
            ((∑ l' ∈ Finset.range n, if i + 1 ≤ L l l' then (1 : ℝ) else 0) - P.m (i + 1)) *
              (P.bse L s n η * P.del L s η l i)) := by
        intro η
        have h3 : ∑ l ∈ Finset.range n, P.lder L s η l =
            -(∑ l ∈ Finset.range n, P.Ψ P.k s (P.f L η l P.k)) +
              ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n, P.m (i + 1) * P.del L s η l i := by
          simp only [Par.lder]
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_comm]
        rw [h3, P.sum_top hR s η n]
        have h4 : ∀ c : ℕ → ℕ → ℝ, ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n,
            (c i l - P.m (i + 1)) * (P.bse L s n η * P.del L s η l i) =
            P.bse L s n η * (∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n, c i l * P.del L s η l i -
              ∑ i ∈ Finset.range P.k, ∑ l ∈ Finset.range n, P.m (i + 1) * P.del L s η l i) := by
          intro c
          simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
        rw [h4]
        ring
      simp only [h2]
      have h5 : ∀ i ∈ Finset.range P.k, ∀ l ∈ Finset.range n, Integrable (fun η =>
          ((∑ l' ∈ Finset.range n, if i + 1 ≤ L l l' then (1 : ℝ) else 0) - P.m (i + 1)) *
              (P.bse L s n η * P.del L s η l i)) noise := fun i hi l hl =>
        ((h.nice_bse_del hs (Finset.mem_range.1 hl) (Finset.mem_range.1 hi)).integrable_noise
          L).const_mul _
      rw [integral_neg, integral_add (((h.nice_bse hs n).integrable_noise L).const_mul _)
        (integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun l hl => h5 i hi l hl),
        integral_const_mul, integral_finsetSum _ fun i hi => integrable_finsetSum _ fun l hl =>
          h5 i hi l hl]
      congr 2
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [integral_finsetSum _ fun l hl => h5 i hi l hl]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [integral_const_mul, sub_mul, Finset.sum_mul]
    have h6 : ∀ i ∈ Finset.range P.k, ∀ l ∈ Finset.range n, Integrable (fun R =>
        ∑ l' ∈ Finset.range n, (if i + 1 ≤ levR P.k R l l' then (1 : ℝ) else 0) * q i l R) μ :=
      fun i hi l hl => integrable_finsetSum _ fun l' _ =>
        iq' i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl) l'
    have h7 : ∀ i ∈ Finset.range P.k, ∀ l ∈ Finset.range n, Integrable (fun R =>
        ∑ l' ∈ Finset.range n, (if i + 1 ≤ levR P.k R l l' then (1 : ℝ) else 0) * q i l R -
            P.m (i + 1) * q i l R) μ := fun i hi l hl =>
      (h6 i hi l hl).sub ((iq i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl)).const_mul _)
    rw [h1, integral_neg, integral_add (i0.const_mul _) (integrable_finsetSum _ fun i hi =>
      integrable_finsetSum _ fun l hl => h7 i hi l hl), integral_const_mul,
      integral_finsetSum _ fun i hi => integrable_finsetSum _ fun l hl => h7 i hi l hl]
    congr 2
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum _ fun l hl => h7 i hi l hl]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [integral_sub (h6 i hi l hl)
      ((iq i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl)).const_mul _), integral_const_mul,
      integral_finsetSum _ fun l' _ => iq' i (Finset.mem_range.1 hi) l (Finset.mem_range.1 hl) l']
  rw [e2, e1, neg_mul, mul_add, Finset.mul_sum, mul_assoc]
  congr 2
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hi' := Finset.mem_range.1 hi
  have hl' := Finset.mem_range.1 hl
  rw [hm i hi']
  exact (hμ.gg_lev hk hl' hi' (h.nice_bse_del hs hl' hi')).symm

end CascadeDeriv

/-! ### Gaussian representation of the fields -/

/-- The coefficients of the field of the point `l` in the noise of the first `N` points. -/
private def coef (b : ℝ) (k N : ℕ) (L : ℕ → ℕ → ℕ) (l : ℕ) (c : Fin N × Fin k) : ℝ :=
  if rep L (c.2.1 + 1) l = c.1.1 then b else 0

section Representation

variable {k N n : ℕ} {L L' : ℕ → ℕ → ℕ} {b h : ℝ}

private theorem fld_eq_sum (b h : ℝ) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) (l j : ℕ) :
    fld b h L η l j = h + ∑ i ∈ Finset.range j, b * η (rep L (i + 1) l, i) := by
  induction j with
  | zero => simp [fld]
  | succ j ih => rw [fld, ih, Finset.sum_range_succ, add_assoc]

private theorem fld_eq_dotp {l : ℕ} (hl : l < N) (b h : ℝ) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) :
    fld b h L η l k = h + dotp (coef b k N L l) fun c => η (c.1.1, c.2.1) := by
  rw [fld_eq_sum, dotp, Fintype.sum_prod_type_right, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single ⟨rep L (j.1 + 1) l, (rep_le _ _ _).trans_lt hl⟩]
  · simp [coef]
  · intro r _ hr
    have h1 : rep L (j.1 + 1) l ≠ r.1 := fun h => hr (Fin.ext h.symm)
    simp [coef, h1]
  · simp

private theorem sum_levels {a : ℕ} (ha : a ≤ k) (b : ℝ) :
    ∑ j ∈ Finset.range k, (if j + 1 ≤ a then b ^ 2 else 0) = b ^ 2 * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have h1 : (Finset.range k).filter (fun j => j + 1 ≤ a) = Finset.range a := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h1, Finset.card_range]

/-- The covariance of the fields is `b ^ 2` times the level. -/
private theorem dotp_coef (hL : Lev k L) {l l' : ℕ} (hl : l < N) (_hl' : l' < N) (b : ℝ) :
    dotp (coef b k N L l) (coef b k N L l') = b ^ 2 * L l l' := by
  rw [dotp, Fintype.sum_prod_type_right, ← sum_levels (hL.le_top l l') b, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single ⟨rep L (j.1 + 1) l, (rep_le _ _ _).trans_lt hl⟩]
  · by_cases h1 : j.1 + 1 ≤ L l l'
    · simp [coef, h1, hL.rep_congr h1, sq]
    · have h2 : rep L (j.1 + 1) l' ≠ rep L (j.1 + 1) l := fun h =>
        h1 (hL.le_of_rep_eq j.2 h.symm)
      simp [coef, h1, h2]
  · intro r _ hr
    have h1 : rep L (j.1 + 1) l ≠ r.1 := fun h => hr (Fin.ext h.symm)
    simp [coef, h1]
  · simp

private theorem map_noise (N k : ℕ) :
    noise.map (fun η (c : Fin N × Fin k) => η (c.1.1, c.2.1)) = stdG (Fin N × Fin k) := by
  have h1 : iIndepFun (fun (i : ℕ × ℕ) (η : ℕ × ℕ → ℝ) => η i) noise :=
    iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  have hinj : Function.Injective fun c : Fin N × Fin k => (c.1.1, c.2.1) := by
    intro c c' hc
    have h2 := (Prod.mk.inj hc).1
    have h3 := (Prod.mk.inj hc).2
    exact Prod.ext (Fin.ext h2) (Fin.ext h3)
  have h2 := h1.precomp hinj
  rw [iIndepFun_iff_map_fun_eq_pi_map fun c =>
    (measurable_pi_apply ((c.1.1, c.2.1) : ℕ × ℕ)).aemeasurable] at h2
  refine h2.trans ?_
  unfold stdG
  congr 1
  funext c
  exact Measure.infinitePi_map_eval (fun _ : ℕ × ℕ => gaussianReal 0 1) (c.1.1, c.2.1)

private theorem integral_fld {ι : Type*} [Finite ι] (pts : ι → ℕ) (hpts : ∀ i, pts i < N) (b h : ℝ)
    (L : ℕ → ℕ → ℕ) {F : (ι → ℝ) → ℝ} (hF : Measurable F) :
    ∫ η, F (fun i => fld b h L η (pts i) k) ∂noise =
      ∫ g, F (fun i => h + dotp (coef b k N L (pts i)) g) ∂stdG (Fin N × Fin k) := by
  have hm : Measurable fun g : Fin N × Fin k → ℝ => F fun i => h + dotp (coef b k N L (pts i)) g :=
    hF.comp (measurable_pi_iff.2 fun i => (measurable_dotp _).const_add h)
  rw [← map_noise, integral_map (measurable_pi_iff.2 fun c =>
    measurable_pi_apply ((c.1.1, c.2.1) : ℕ × ℕ)).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [fld_eq_dotp (hpts _)]

/-- The law of the fields depends only on the levels. -/
private theorem integral_fld_congr {ι : Type*} [Finite ι] (hL : Lev k L) (hL' : Lev k L')
    (p p' : ι → ℕ) (hp : ∀ i j, L (p i) (p j) = L' (p' i) (p' j)) (b h : ℝ) {F : (ι → ℝ) → ℝ}
    (hF : Measurable F) : ∫ η, F (fun i => fld b h L η (p i) k) ∂noise =
      ∫ η, F (fun i => fld b h L' η (p' i) k) ∂noise := by
  cases nonempty_fintype ι
  have h1 : ∀ i, p i < ∑ j, (p j + p' j) + 1 := fun i => by
    have := Finset.single_le_sum (f := fun j => p j + p' j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have h2 : ∀ i, p' i < ∑ j, (p j + p' j) + 1 := fun i => by
    have := Finset.single_le_sum (f := fun j => p j + p' j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  rw [integral_fld p h1 b h L hF, integral_fld p' h2 b h L' hF]
  exact integral_law_eq (fun i => coef b k _ L (p i)) (fun i => coef b k _ L' (p' i))
    (fun i j => by rw [dotp_coef hL (h1 i) (h1 j), dotp_coef hL' (h2 i) (h2 j), hp i j])
    (F := fun v => F fun i => h + v i)
    (hF.comp (measurable_pi_iff.2 fun i => by fun_prop))

end Representation

/-! ### Averages over many points -/

/-- The average of `X` over the fields of the first `M` points. -/
private noncomputable def xbar (X : ℝ → ℝ) (b h : ℝ) (k M : ℕ) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) :
    ℝ := (∑ l ∈ Finset.range M, X (fld b h L η l k)) / M

/-- The product of the values of `X` at the fields of given points. -/
private noncomputable def xprod (X : ℝ → ℝ) (b h : ℝ) (k : ℕ) {n : ℕ} (p : Fin n → ℕ)
    (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) : ℝ := ∏ i, X (fld b h L η (p i) k)

section Many

variable {X : ℝ → ℝ} {B b h : ℝ} {k : ℕ} {μ : Measure Arr}

private theorem xbar_nonneg (h0 : ∀ y, 0 ≤ X y) (b h : ℝ) (k M : ℕ) (L : ℕ → ℕ → ℕ)
    (η : ℕ × ℕ → ℝ) : 0 ≤ xbar X b h k M L η :=
  div_nonneg (Finset.sum_nonneg fun _ _ => h0 _) (Nat.cast_nonneg _)

private theorem xbar_le (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ) (k M : ℕ)
    (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) : xbar X b h k M L η ≤ B := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) hB0 ?_
  calc _ ≤ ∑ _l ∈ Finset.range M, B := Finset.sum_le_sum fun _ _ => hB _
    _ = B * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

private theorem measurable_xbar (hX : Measurable X) (b h : ℝ) (k M : ℕ) (L : ℕ → ℕ → ℕ) :
    Measurable (xbar X b h k M L) :=
  (Finset.measurable_sum _ fun l _ => hX.comp (measurable_fld b h L l k)).div_const _

private theorem xbar_local (X : ℝ → ℝ) (b h : ℝ) (k M : ℕ) {L L' : ℕ → ℕ → ℕ}
    (hL : ∀ i < M, ∀ j < M, L i j = L' i j) : xbar X b h k M L = xbar X b h k M L' := by
  funext η
  unfold xbar
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  rw [fld_local (fun i hi => hL i (by omega) l hl')]

private theorem nice_xbar (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ)
    (k M : ℕ) {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, 0 ≤ x → x ≤ B → |φ x| ≤ C) :
    Nice M C fun L η => φ (xbar X b h k M L η) :=
  ⟨fun L => hφ.comp (measurable_xbar hX b h k M L),
    fun L η => hC _ (xbar_nonneg h0 b h k M L η) (xbar_le h0 hB b h k M L η),
    fun L L' hL => by simp only [xbar_local X b h k M hL]⟩

/-- Expected `n`-th moments of `X̄ / (1 + s X̄)`. -/
private noncomputable def DD (X : ℝ → ℝ) (b h : ℝ) (k : ℕ) (μ : Measure Arr) (M n : ℕ) (s : ℝ) :
    ℝ := av μ k fun L η => (xbar X b h k M L η / (1 + s * xbar X b h k M L η)) ^ n

private theorem nice_DD (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ)
    (k M n : ℕ) {s : ℝ} (hs : s ∈ UU B) : Nice M ((2 * B) ^ n)
      fun L η => (xbar X b h k M L η / (1 + s * xbar X b h k M L η)) ^ n := by
  refine nice_xbar hX h0 hB b h k M (φ := fun x => (x / (1 + s * x)) ^ n)
    ((measurable_id.div ((measurable_id.const_mul s).const_add 1)).pow_const n) fun x hx hxB => ?_
  have h1 := half_le hx hxB hs
  have hpos : 0 < 1 + s * x := by linarith
  rw [abs_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  rw [div_le_iff₀ hpos]
  nlinarith

private theorem hasDerivAt_DD [IsProbabilityMeasure μ] (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y)
    (hB : ∀ y, X y ≤ B) (b h : ℝ) (k M n : ℕ) {s : ℝ} (hs : s ∈ UU B) :
    HasDerivAt (DD X b h k μ M n) (-(n : ℝ) * DD X b h k μ M (n + 1) s) s := by
  have h2 : ∀ s ∈ UU B, Nice M (n * (2 * B) ^ (n + 1)) fun L η =>
      -(n : ℝ) * (xbar X b h k M L η / (1 + s * xbar X b h k M L η)) ^ (n + 1) := by
    intro s hs
    have h3 := nice_DD hX h0 hB b h k M (n + 1) hs
    refine ⟨fun L => (h3.meas L).const_mul _, fun L η => ?_, fun L L' hL => ?_⟩
    · rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (h3.bdd L η) (Nat.cast_nonneg n)
    · have := h3.loc L L' hL
      funext η
      exact congrArg (fun x => -(n : ℝ) * x) (congrFun this η)
  refine (hasDerivAt_av (UU_open B) (fun s hs => nice_DD hX h0 hB b h k M n hs) h2
    (fun s hs L η => ?_) k hs).congr_deriv ?_
  · set x := xbar X b h k M L η with hx
    have hx0 : 0 ≤ x := xbar_nonneg h0 b h k M L η
    have hxB : x ≤ B := xbar_le h0 hB b h k M L η
    have h3 := (top_facts (X := fun _ => x) measurable_const (fun _ => hx0) fun _ => hxB).2.2.2.2.2
      s hs 0
    refine (h3.pow n).congr_deriv ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
  · unfold DD av
    simp only [integral_const_mul]

private theorem lvl_zero (b : ℝ) (m : ℕ → ℝ) (k r : ℕ) : lvl b m k (fun _ => 0) r = fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext y
    rw [lvl, ih, stp]
    split_ifs <;> simp

private theorem abs_xprod_le (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) {n : ℕ} (p : Fin n → ℕ)
    (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) : |xprod X b h k p L η| ≤ B ^ n := by
  unfold xprod
  rw [Finset.abs_prod]
  calc _ ≤ ∏ _i : Fin n, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
        rw [abs_of_nonneg (h0 _)]; exact hB _
    _ = B ^ n := by simp

private theorem nice_xprod (hX : Measurable X) (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ)
    (k : ℕ) {n N : ℕ} (p : Fin n → ℕ) (hp : ∀ i, p i < N) : Nice N (B ^ n) (xprod X b h k p) := by
  refine ⟨fun L => Finset.measurable_prod _ fun i _ => hX.comp (measurable_fld b h L (p i) k),
    fun L η => abs_xprod_le h0 hB p L η, fun L L' hL => ?_⟩
  funext η
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fld_local (fun j hj => hL j (hj.trans_lt (hp i)) _ (hp i))]

/-- The average of a product does not depend on the choice of distinct points. -/
private theorem av_xprod [IsProbabilityMeasure μ] (hμ : GGArray μ) (hX : Measurable X)
    (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ) (k : ℕ) {n : ℕ} (p : Fin n → ℕ)
    (hp : Function.Injective p) :
    av μ k (xprod X b h k p) = av μ k (xprod X b h k (Fin.val : Fin n → ℕ)) := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_injective_extend p hp
  have h1 := hμ.exch ρ hρ
  have hn : Nice n (B ^ n) (xprod X b h k (Fin.val : Fin n → ℕ)) :=
    nice_xprod hX h0 hB b h k _ fun i => i.2
  have h2 : av μ k (xprod X b h k (Fin.val : Fin n → ℕ)) =
      ∫ R, ∫ η, xprod X b h k (Fin.val : Fin n → ℕ) (levR k (Arr.perm ρ R)) η ∂noise ∂μ := by
    unfold av
    rw [← h1.map_eq, integral_map h1.measurable.aemeasurable (hn.measurable k).aestronglyMeasurable,
      h1.map_eq]
  rw [h2]
  refine integral_congr_ae ?_
  filter_upwards [hμ.lev k, hμ.ae_perm hρ (hμ.lev k)] with R hR hR'
  refine integral_fld_congr hR hR' p Fin.val (fun i j => ?_) b h (F := fun v => ∏ i, X (v i))
    (Finset.measurable_prod _ fun i _ => hX.comp (measurable_pi_apply i))
  simp only [levR, Arr.perm, hρ']

private theorem xbar_pow (X : ℝ → ℝ) (b h : ℝ) (k M n : ℕ) (L : ℕ → ℕ → ℕ) (η : ℕ × ℕ → ℝ) :
    xbar X b h k M L η ^ n =
      1 / (M : ℝ) ^ n * ∑ p : Fin n → Fin M, xprod X b h k (fun i => (p i : ℕ)) L η := by
  unfold xbar xprod
  rw [div_pow, Finset.sum_range, Fintype.sum_pow, div_eq_mul_inv, one_div, mul_comm]

private theorem abs_DD_zero_sub_le [IsProbabilityMeasure μ] (hμ : GGArray μ) (hX : Measurable X)
    (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ) (k n : ℕ) {M : ℕ} (hM : 0 < M) :
    |DD X b h k μ M n 0 - av μ k (xprod X b h k (Fin.val : Fin n → ℕ))| ≤
      2 * B ^ n * (1 - (M.descFactorial n : ℝ) / (M : ℝ) ^ n) := by
  classical
  have hM' : (0 : ℝ) < (M : ℝ) ^ n := by positivity
  set v := av μ k (xprod X b h k (Fin.val : Fin n → ℕ)) with hv
  have hN : ∀ p : Fin n → Fin M, Nice M (B ^ n) (xprod X b h k fun i => (p i : ℕ)) := fun p =>
    nice_xprod hX h0 hB b h k _ fun i => (p i).2
  have h1 : DD X b h k μ M n 0 =
      1 / (M : ℝ) ^ n * ∑ p : Fin n → Fin M, av μ k (xprod X b h k fun i => (p i : ℕ)) := by
    unfold DD av
    simp only [zero_mul, add_zero, div_one, xbar_pow, integral_const_mul]
    congr 1
    rw [← integral_finsetSum _ fun p _ => (hN p).integrable k]
    exact integral_congr_ae (ae_of_all _ fun R => integral_finsetSum _ fun p _ =>
      (hN p).integrable_noise _)
  have hvb : |v| ≤ B ^ n := (nice_xprod hX h0 hB b h k _ fun i => i.2).abs_av_le k
  have hc : (Finset.univ.filter fun p : Fin n → Fin M => Function.Injective p).card =
      M.descFactorial n := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hcard : (Finset.univ : Finset (Fin n → Fin M)).card = M ^ n := by simp
  have h2 : DD X b h k μ M n 0 - v = 1 / (M : ℝ) ^ n * ∑ p : Fin n → Fin M,
      (av μ k (xprod X b h k fun i => (p i : ℕ)) - v) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, h1, mul_sub]
    push_cast
    field_simp
  have h3 : ∀ p : Fin n → Fin M, |av μ k (xprod X b h k fun i => (p i : ℕ)) - v| ≤
      if Function.Injective p then 0 else 2 * B ^ n := by
    intro p
    split_ifs with hp
    · rw [hv, av_xprod hμ hX h0 hB b h k (fun i => (p i : ℕ)) (Fin.val_injective.comp hp),
        sub_self, abs_zero]
    · refine (abs_sub _ _).trans ?_
      have := (hN p).abs_av_le (μ := μ) k
      linarith
  rw [h2, abs_mul, abs_of_nonneg (by positivity)]
  have h4 : |∑ p : Fin n → Fin M, (av μ k (xprod X b h k fun i => (p i : ℕ)) - v)| ≤
      ((M : ℝ) ^ n - M.descFactorial n) * (2 * B ^ n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => h3 p).trans ?_)
    have h5 : ∀ p : Fin n → Fin M, (if Function.Injective p then (0 : ℝ) else 2 * B ^ n) =
        2 * B ^ n - if Function.Injective p then 2 * B ^ n else 0 := fun p => by
      split_ifs <;> ring
    simp only [h5]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, ← Finset.sum_filter, Finset.sum_const, hc,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    linarith
  calc _ ≤ 1 / (M : ℝ) ^ n * (((M : ℝ) ^ n - M.descFactorial n) * (2 * B ^ n)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by field_simp

private theorem tendsto_DD_zero [IsProbabilityMeasure μ] (hμ : GGArray μ) (hX : Measurable X)
    (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ) (k n : ℕ) :
    Tendsto (fun M => DD X b h k μ M n 0 - av μ k (xprod X b h k (Fin.val : Fin n → ℕ))) atTop
      (𝓝 0) := by
  have h1 : Tendsto (fun M : ℕ => (M.descFactorial n : ℝ) / (M : ℝ) ^ n) atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).1 (isEquivalent_descFactorial n)
    filter_upwards [eventually_gt_atTop 0] with M hM
    positivity
  have h2 : Tendsto (fun M : ℕ => 2 * B ^ n * (1 - (M.descFactorial n : ℝ) / (M : ℝ) ^ n)) atTop
      (𝓝 0) := by
    have := (h1.const_sub 1).const_mul (2 * B ^ n)
    simpa using this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with M hM
  exact abs_DD_zero_sub_le hμ hX h0 hB b h k n hM

private theorem VV_zero (X : ℝ → ℝ) (b h : ℝ) (k n : ℕ) (m : ℕ → ℝ) (μ : Measure Arr) :
    VV (casP k m b h X) μ n 0 = av μ k (xprod X b h k (Fin.val : Fin n → ℕ)) := by
  have h1 : ∀ L η, (casP k m b h X).bse L 0 n η = xprod X b h k (Fin.val : Fin n → ℕ) L η := by
    intro L η
    unfold Par.bse xprod
    rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun l _ => ?_
    have h2 : ∀ j y, (casP k m b h X).Φ j 0 y = 0 := fun j y => by
      simp only [casP, zero_mul, add_zero, Real.log_one, lvl_zero]
    have h3 : ∀ i, (casP k m b h X).wgt L 0 η l i = 1 := fun i => by
      unfold Par.wgt
      simp [h2]
    simp only [Par.fac, h3, Finset.prod_const_one, mul_one]
    simp [casP, dlvl, Par.f]
  unfold VV av
  simp only [h1]
  rfl

/-- **The limit of the averages over many points.** The mean of `log (1 + X̄)`, where `X̄` is the
average of `X` over the fields of the first `M` points, tends to the value of the recursion. -/
private theorem tree_limit [IsProbabilityMeasure μ] (hμ : GGArray μ) (hX : Measurable X)
    (h0 : ∀ y, 0 ≤ X y) (hB : ∀ y, X y ≤ B) (b h : ℝ) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, |av μ k (fun L η => Real.log (1 + xbar X b h k M L η)) -
      lvl b (mpar μ k) k (fun y => Real.log (1 + X y)) k h| ≤ ε := by
  have hB0 : 0 ≤ B := (h0 0).trans (hB 0)
  set P := casP k (mpar μ k) b h X with hP
  have hC : Casc P (1 + 2 * B) (2 * B) (UU B) := casc_casP hX h0 hB (fun j => measureReal_nonneg)
    (fun j => measureReal_le_one) h
  set E := 2 * B * Real.exp (2 * (1 + 2 * B)) ^ k with hE
  have hE1 : (1 : ℝ) ≤ Real.exp (2 * (1 + 2 * B)) ^ k :=
    one_le_pow₀ (Real.one_le_exp (by positivity))
  have hE0 : 0 ≤ E := by positivity
  have hVd : ∀ n, ∀ s ∈ UU B, HasDerivAt (VV P μ n) (-(n : ℝ) * VV P μ (n + 1) s) s :=
    fun n s hs => hC.hasDerivAt_VV hμ (UU_open B) hk (fun i _ => rfl) n hs
  have hVb : ∀ n, ∀ s ∈ UU B, |VV P μ n s| ≤ E ^ n := fun n s hs =>
    (hC.nice_bse hs n).abs_av_le k
  have hmain : ∀ᶠ M in atTop, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |DD X b h k μ M 1 s - VV P μ 1 s| ≤ ε := by
    refine hierarchy (d := fun M n s => DD X b h k μ M (n + 1) s - VV P μ (n + 1) s)
      (B := E + 1) (C := 2 * (E + 1)) (by positivity) (by positivity) ?_ ?_ ?_ 0 hε
    · intro M n s hs
      have hs' := Icc_subset_UU hB0 hs
      refine ((hasDerivAt_DD hX h0 hB b h k M (n + 1) hs').sub (hVd (n + 1) s hs')).congr_deriv ?_
      push_cast
      ring
    · intro M n s hs
      have hs' := Icc_subset_UU hB0 hs
      have h1 := (nice_DD hX h0 hB b h k M (n + 1) hs').abs_av_le (μ := μ) k
      have h2 := hVb (n + 1) s hs'
      have h3 : (2 * B) ^ (n + 1) ≤ (E + 1) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) _
      have h4 : E ^ (n + 1) ≤ (E + 1) ^ (n + 1) := pow_le_pow_left₀ hE0 (by linarith) _
      refine (abs_sub _ _).trans ?_
      calc _ ≤ (E + 1) ^ (n + 1) + (E + 1) ^ (n + 1) :=
            add_le_add (h1.trans h3) (h2.trans h4)
        _ = _ := by ring
    · intro n
      have := tendsto_DD_zero hμ hX h0 hB b h k (n + 1)
      rw [hP]
      simpa only [VV_zero] using this
  -- the first average of the cascade is the derivative of the recursion
  have hV1 : ∀ s ∈ UU B, VV P μ 1 s = P.Ψ 0 s h := by
    intro s hs
    have h1 : VV P μ 1 s = ∫ _R, P.Ψ 0 s h ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hμ.lev k] with R hR
      have h2 := hC.integral_bse_succ hs hR 0
      simp only [Finset.range_zero, Finset.sum_empty, Finset.sum_const_zero, add_zero] at h2
      have h3 : ∀ η, P.bse (levR k R) s 0 η = 1 := fun η => rfl
      simp only [h3, integral_const, probReal_univ, smul_eq_mul, mul_one] at h2
      exact h2
    rw [h1]
    simp
  have hLd : ∀ M, ∀ s ∈ UU B, HasDerivAt
      (fun s => av μ k fun L η => Real.log (1
        + s * xbar X b h k M L η)) (DD X b h k μ M 1 s) s := by
    intro M s hs
    refine hasDerivAt_av (UU_open B) (C := 1 + 2 * B) (C' := (2 * B) ^ 1) (n := M)
      (G := fun s L η => Real.log (1 + s * xbar X b h k M L η))
      (G' := fun s L η => (xbar X b h k M L η / (1 + s * xbar X b h k M L η)) ^ 1)
      (fun s hs => ?_) (fun s hs => nice_DD hX h0 hB b h k M 1 hs) (fun s hs L η => ?_) k hs
    · refine nice_xbar hX h0 hB b h k M (φ := fun x => Real.log (1 + s * x))
        (Real.measurable_log.comp ((measurable_id.const_mul s).const_add 1)) fun x hx hxB => ?_
      exact (top_facts (X := fun _ => x) measurable_const (fun _ => hx) fun _ => hxB).2.2.1 s hs 0
    · rw [pow_one]
      exact (top_facts (X := fun _ => xbar X b h k M L η) measurable_const
        (fun _ => xbar_nonneg h0 b h k M L η) fun _ => xbar_le h0 hB b h k M L η).2.2.2.2.1 s hs 0
  filter_upwards [hmain] with M hM
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := ε)
    (f := fun s => (av μ k fun L η => Real.log (1 + s * xbar X b h k M L η)) - P.Φ 0 s h)
    (f' := fun s => DD X b h k μ M 1 s - P.Ψ 0 s h)
    (fun s hs => ((hLd M s (Icc_subset_UU hB0 hs)).sub
      (hC.dΦ 0 (Nat.zero_le _) s (Icc_subset_UU hB0 hs) h)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      rw [Real.norm_eq_abs, ← hV1 s (Icc_subset_UU hB0 hs')]
      exact hM s hs')
  have h2 : P.Φ 0 0 h = 0 := by
    rw [hP]
    simp only [casP, zero_mul, add_zero, Real.log_one, lvl_zero]
  have h3 : P.Φ 0 1 h = lvl b (mpar μ k) k (fun y => Real.log (1 + X y)) k h := by
    rw [hP]
    simp only [casP, one_mul, Nat.sub_zero]
  have h4 : (av μ k fun L η => Real.log (1 + 0 * xbar X b h k M L η)) = 0 := by
    unfold av
    simp
  simp only [h2, h3, h4, one_mul, sub_zero, Real.norm_eq_abs] at h1
  exact h1

end Many

/-! ### From the limit law to Parisi parameters -/

section Limit

variable {μ : Measure Arr} {β h : ℝ}

private theorem GGArray.gram (hμ : GGArray μ) (β : ℝ) (M : ℕ) : ∀ᵐ R ∂μ,
    ∃ a : Fin M → Fin M → ℝ, ∀ i j, dotp (a i) (a j) = β ^ 2 * (R i j : ℝ) := by
  filter_upwards [hμ.symm, hμ.psd] with R h1 h2
  refine exists_gram (fun i j => β ^ 2 * (R i j : ℝ)) (fun i j => by simp only [h1 i j]) fun c => ?_
  have h3 := h2 M fun i => if h : i < M then β * c ⟨i, h⟩ else 0
  simp only [Finset.sum_range] at h3
  refine h3.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  simp only [Fin.is_lt, dite_true, Fin.eta]
  ring

private theorem continuous_covM (β : ℝ) (M : ℕ) :
    Continuous fun (R : Arr) (i j : Fin M) => β ^ 2 * (R i j : ℝ) := by
  refine continuous_pi fun i => continuous_pi fun j => continuous_const.mul ?_
  exact continuous_subtype_val.comp ((continuous_apply (j : ℕ)).comp (continuous_apply (i : ℕ)))

private theorem integrable_lamM [IsProbabilityMeasure μ] (β h : ℝ) (M : ℕ) :
    Integrable (fun R : Arr => lamM h M fun i j => β ^ 2 * (R i j : ℝ)) μ := by
  have h1 : Continuous fun R : Arr => lamM h M fun i j => β ^ 2 * (R i j : ℝ) :=
    (continuous_lamM h M).comp (continuous_covM β (M + 1))
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Arr)).exists_bound_of_continuousOn h1.continuousOn
  exact Integrable.of_bound h1.aestronglyMeasurable C (ae_of_all _ fun R => hC R (Set.mem_univ _))

/-- The truncated top function. -/
private noncomputable def xK (K : ℕ) (y : ℝ) : ℝ := Real.exp (min (Real.log (Real.cosh y)) K) - 1

private theorem xK_nonneg (K : ℕ) (y : ℝ) : 0 ≤ xK K y :=
  sub_nonneg.2 (Real.one_le_exp (le_min (log_cosh_nonneg y) (Nat.cast_nonneg K)))

private theorem xK_le (K : ℕ) (y : ℝ) : xK K y ≤ Real.exp K - 1 :=
  sub_le_sub_right (Real.exp_le_exp.2 (min_le_right _ _)) 1

private theorem one_add_xK_le (K : ℕ) (y : ℝ) : 1 + xK K y ≤ Real.cosh y := by
  unfold xK
  rw [add_sub_cancel]
  exact (Real.exp_le_exp.2 (min_le_left _ _)).trans_eq (Real.exp_log (Real.cosh_pos y))

private theorem measurable_xK (K : ℕ) : Measurable (xK K) := by
  unfold xK
  exact ((continuous_log_cosh.min continuous_const).rexp.sub continuous_const).measurable

private theorem log_one_add_xK (K : ℕ) (y : ℝ) :
    Real.log (1 + xK K y) = min (Real.log (Real.cosh y)) K := by
  unfold xK
  rw [add_sub_cancel, Real.log_exp]

/-- The cavity functional of the discretised array is at least the truncated average. -/
private theorem xbar_le_lamG {k : ℕ} (b h : ℝ) (K M : ℕ) (L : ℕ → ℕ → ℕ) :
    ∫ η, Real.log (1 + xbar (xK K) b h k (M + 1) L η) ∂noise ≤
      lamG h fun i : Fin (M + 1) => coef b k (M + 1) L i := by
  have hM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have h1 : ∀ η, Real.log (1 + xbar (xK K) b h k (M + 1) L η) =
      (fun v : Fin (M + 1) → ℝ => Real.log (1 + (∑ i, xK K (v i)) / ((M + 1 : ℕ) : ℝ)))
        fun i => fld b h L η i k := fun η => by
    simp only [xbar, Finset.sum_range]
  have hFm : Measurable fun v : Fin (M + 1) → ℝ =>
      Real.log (1 + (∑ i, xK K (v i)) / ((M + 1 : ℕ) : ℝ)) :=
    Real.measurable_log.comp (((Finset.measurable_sum _ fun i _ =>
      (measurable_xK K).comp (measurable_pi_apply i)).div_const _).const_add 1)
  simp only [h1]
  rw [integral_fld (N := M + 1) (fun i : Fin (M + 1) => (i : ℕ)) (fun i => i.2) b h L hFm, lamG_eq]
  have h2 : ∀ v : Fin (M + 1) → ℝ, 0 ≤ (∑ i, xK K (v i)) / ((M + 1 : ℕ) : ℝ) := fun v =>
    div_nonneg (Finset.sum_nonneg fun i _ => xK_nonneg K _) hM.le
  have h3 : ∀ v : Fin (M + 1) → ℝ, Real.log (1 + (∑ i, xK K (v i)) / ((M + 1 : ℕ) : ℝ)) ≤
      Real.log ((∑ i, Real.cosh (v i)) / Fintype.card (Fin (M + 1))) := by
    intro v
    refine Real.log_le_log (by have := h2 v; linarith) ?_
    rw [Fintype.card_fin, le_div_iff₀ hM, add_mul, div_mul_cancel₀ _ hM.ne', one_mul]
    calc _ = ∑ i, (1 + xK K (v i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => one_add_xK_le K _
  refine integral_mono ?_ ?_ fun g => h3 _
  · refine Integrable.of_bound (hFm.comp (measurable_pi_iff.2 fun i =>
      (measurable_dotp _).const_add h)).aestronglyMeasurable (Real.exp K) (ae_of_all _ fun g => ?_)
    set v : Fin (M + 1) → ℝ := fun i => h + dotp (coef b k (M + 1) L i) g with hv
    change ‖Real.log (1 + (∑ i, xK K (v i)) / ((M + 1 : ℕ) : ℝ))‖ ≤ _
    have h4 := h2 v
    have h5 : (∑ i, xK K (v i)) / ((M + 1 : ℕ) : ℝ) ≤ Real.exp K - 1 := by
      rw [div_le_iff₀ hM]
      calc _ ≤ ∑ _i : Fin (M + 1), (Real.exp K - 1) := Finset.sum_le_sum fun i _ => xK_le K _
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
    refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
    linarith
  · have h6 := integrable_lse (F := fun (_ : Fin (M + 1)) x => Real.log (Real.cosh (h + x)))
      (fun _ => continuous_log_cosh.comp (continuous_const.add continuous_id)) (fun _ x => by
        have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
          (f := fun x => Real.log (Real.cosh (h + x)))
          (f' := fun x => Real.sinh (h + x) / Real.cosh (h + x)) (s := Set.univ) (x := 0) (y := x)
          (fun x _ => (hasDerivAt_log_cosh h x).hasDerivWithinAt)
          (fun x _ => abs_sinh_div_cosh_le _) convex_univ (Set.mem_univ _) (Set.mem_univ _)
        simpa using h2) (fun i : Fin (M + 1) => coef b k (M + 1) L i)
    refine (h6.sub (integrable_const (Real.log (Fintype.card (Fin (M + 1)))))).congr
      (ae_of_all _ fun g => ?_)
    have h7 : 0 < ∑ i : Fin (M + 1), Real.cosh (h + dotp (coef b k (M + 1) L i) g) :=
      Finset.sum_pos (fun s _ => Real.cosh_pos _) Finset.univ_nonempty
    have hc : (0 : ℝ) < Fintype.card (Fin (M + 1)) := by rw [Fintype.card_fin]; exact hM
    change (lse fun i : Fin (M + 1) => Real.log (Real.cosh (h + dotp (coef b k (M + 1) L i) g))) -
      Real.log (Fintype.card (Fin (M + 1))) = _
    beta_reduce
    rw [Real.log_div h7.ne' hc.ne', lse]
    congr 2
    exact Finset.sum_congr rfl fun s _ => Real.exp_log (Real.cosh_pos _)

/-- **Lower bound for the cavity functional.** -/
private theorem lvl_le_lam [IsProbabilityMeasure μ] (hμ : GGArray μ) (β h : ℝ) {k : ℕ} (hk : 0 < k)
    {ℓ : ℝ} (hℓ : ∀ M, ∫ R, lamM h M (fun i j => β ^ 2 * (R i j : ℝ)) ∂μ ≤ ℓ) :
    lvl (Real.sqrt (β ^ 2 / k)) (mpar μ k) k (fun y => Real.log (Real.cosh y)) k h ≤
      ℓ + 3 * (β ^ 2 / k) := by
  set b := Real.sqrt (β ^ 2 / k) with hb
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb2 : b ^ 2 = β ^ 2 / k := Real.sq_sqrt (by positivity)
  -- the bound for finitely many points and a truncated function
  have h1 : ∀ K M : ℕ, av μ k (fun L η => Real.log (1 + xbar (xK K) b h k (M + 1) L η)) ≤
      ℓ + 3 * (β ^ 2 / k) := by
    intro K M
    have hn : Nice (M + 1) (Real.exp K) fun L η => Real.log (1 + xbar (xK K) b h k (M
      + 1) L η) := by
      refine nice_xbar (measurable_xK K) (xK_nonneg K) (xK_le K) b h k (M + 1)
        (φ := fun x => Real.log (1 + x)) (Real.measurable_log.comp (measurable_id.const_add 1))
        fun x hx hxB => ?_
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      refine (Real.log_le_sub_one_of_pos (by linarith)).trans ?_
      linarith
    have h2 : av μ k (fun L η => Real.log (1 + xbar (xK K) b h k (M + 1) L η)) ≤
        ∫ R, (lamM h M (fun i j => β ^ 2 * (R i j : ℝ)) + 3 * (β ^ 2 / k)) ∂μ := by
      refine integral_mono_ae (hn.integrable k) ((integrable_lamM β h M).add
        (integrable_const _)) ?_
      filter_upwards [hμ.gram β (M + 1), hμ.lev k, hμ.nonneg] with R ⟨a, ha⟩ hL h0
      refine (xbar_le_lamG b h K M (levR k R)).trans ?_
      change _ ≤ lamM h M (fun i j => β ^ 2 * (R i j : ℝ)) + 3 * (β ^ 2 / k)
      rw [lamM_eq h M a ha]
      have h3 := abs_lamG_sub_le h (fun i : Fin (M + 1) => coef b k (M + 1) (levR k R) i) a
        (δ := β ^ 2 / k) fun i j => by
          rw [dotp_coef hL i.2 j.2, ha, hb2, levR]
          have h4 : 0 ≤ (k : ℝ) * (R i j : ℝ) := mul_nonneg hk'.le (h0 i j)
          have h5 := Nat.floor_le h4
          have h6 := Nat.lt_floor_add_one ((k : ℝ) * (R i j : ℝ))
          have h7 : β ^ 2 / k * (⌊(k : ℝ) * (R i j : ℝ)⌋₊ : ℝ) - β ^ 2 * (R i j : ℝ) =
              β ^ 2 / k * ((⌊(k : ℝ) * (R i j : ℝ)⌋₊ : ℝ) - k * (R i j : ℝ)) := by
            field_simp
          rw [h7, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ β ^ 2 / k)]
          refine mul_le_of_le_one_right (by positivity) ?_
          rw [abs_le]
          constructor <;> linarith
      have := (abs_le.1 h3).2
      linarith
    refine h2.trans ?_
    rw [integral_add (integrable_lamM β h M) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith [hℓ M]
  -- many points
  have h2 : ∀ K : ℕ, lvl b (mpar μ k) k (fun y => Real.log (1 + xK K y)) k h ≤
      ℓ + 3 * (β ^ 2 / k) := by
    intro K
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM⟩ := (((tree_limit hμ (measurable_xK K) (xK_nonneg K) (xK_le K) b h hk hε).and
      (eventually_ge_atTop 1))).exists
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    have h3 := (abs_le.1 hM.1).1
    linarith [h1 K M']
  -- no truncation
  have h3 := (tendsto_lvl (F := fun K y => Real.log (1 + xK K y))
    (f := fun y => Real.log (Real.cosh y)) (C := 0)
    (fun K => Real.measurable_log.comp ((measurable_xK K).const_add 1))
    (fun K y => by
      rw [log_one_add_xK]; exact le_min (log_cosh_nonneg y) (Nat.cast_nonneg K))
    (fun K y => by
      rw [log_one_add_xK, add_zero]; exact (min_le_left _ _).trans (log_cosh_le_abs y))
    (fun y => by
      simp only [log_one_add_xK]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (Real.log (Real.cosh y))
      filter_upwards [eventually_ge_atTop n] with K hK
      rw [min_eq_left (hn.trans (by exact_mod_cast hK))]) b (m := mpar μ k)
    (fun j => measureReal_nonneg) k k).2.2 h
  exact le_of_tendsto' h3 h2

end Limit

/-! ### Limits of laws of overlap arrays -/

section Extension

variable {n : ℕ}

/-- The entries of an array between the first `n` points. -/
private def resA (n : ℕ) (R : Arr) : Fin n → Fin n → Set.Icc (-1 : ℝ) 1 := fun i j => R i j

/-- The array with given entries between the first `n` points and zero entries elsewhere. -/
private def extA (n : ℕ) (x : Fin n → Fin n → Set.Icc (-1 : ℝ) 1) : Arr := fun i j =>
  if h : i < n ∧ j < n then x ⟨i, h.1⟩ ⟨j, h.2⟩ else ⟨0, by constructor <;> norm_num⟩

private theorem continuous_resA (n : ℕ) : Continuous (resA n) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (j : ℕ)).comp (continuous_apply (i : ℕ))

private theorem continuous_extA (n : ℕ) : Continuous (extA n) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold extA
  by_cases h : i < n ∧ j < n
  · simp only [h, and_self, dite_true]
    exact (continuous_apply _).comp (continuous_apply _)
  · simp only [h, dite_false]
    exact continuous_const

private theorem extA_resA (n : ℕ) (R : Arr) {i j : ℕ} (hi : i < n) (hj : j < n) :
    extA n (resA n R) i j = R i j := by
  simp [extA, resA, hi, hj]

private theorem DepOn.eq_ext {f : Arr → ℝ} (hf : DepOn n f) (R : Arr) :
    f R = f (extA n (resA n R)) :=
  hf _ _ fun _ hi _ hj => (extA_resA n R hi hj).symm

private theorem depOn_ext (n : ℕ) (f : Arr → ℝ) : DepOn n fun R => f (extA n (resA n R)) := by
  intro R R' h
  have h1 : resA n R = resA n R' := by
    funext i j
    exact h i i.2 j j.2
  simp only [h1]

private theorem tendsto_extA (R : Arr) : Tendsto (fun n => extA n (resA n R)) atTop (𝓝 R) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact (extA_resA n R hi hj).symm

/-- Under `HasOuterApproxClosed E` and `CompactSpace E`, a finite measure on `E × [-1, 1]` is
determined by integrals of `f(x) * y^q` for continuous `f : E → ℝ` and `q : ℕ`. -/
private theorem ext_of_powers {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] [CompactSpace E] {κ₁ κ₂ : Measure (E × Set.Icc (-1 : ℝ) 1)}
    [IsFiniteMeasure κ₁] [IsFiniteMeasure κ₂] [OpensMeasurableSpace (E × Set.Icc (-1 : ℝ) 1)]
    (h : ∀ f : E → ℝ, Continuous f → ∀ q : ℕ,
      ∫ p, f p.1 * (p.2 : ℝ) ^ q ∂κ₁ = ∫ p, f p.1 * (p.2 : ℝ) ^ q ∂κ₂) : κ₁ = κ₂ := by
  refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
  -- polynomials
  have h1 : ∀ p : Polynomial ℝ, ∫ x, f x.1 * p.eval (x.2 : ℝ) ∂κ₁ = ∫ x, f x.1 * p.eval (x.2 :
    ℝ) ∂κ₂ := by
    intro p
    have h2 : ∀ (κ : Measure (E × Set.Icc (-1 : ℝ) 1)) [IsFiniteMeasure κ],
        ∫ x, f x.1 * p.eval (x.2 : ℝ) ∂κ = ∑ i ∈ Finset.range (p.natDegree + 1),
          p.coeff i * ∫ x, f x.1 * (x.2 : ℝ) ^ i ∂κ := by
      intro κ _
      have h3 : ∀ i, Integrable (fun x : E × Set.Icc (-1 : ℝ) 1 => f x.1 * (x.2 : ℝ) ^ i) κ :=
        fun i => by
          refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ‖f‖
            (ae_of_all _ fun x => ?_)
          rw [norm_mul, norm_pow, Real.norm_eq_abs (x.2 : ℝ)]
          exact (mul_le_of_le_one_right (norm_nonneg _)
            (pow_le_one₀ (abs_nonneg _) (abs_le.2 x.2.2))).trans (f.norm_coe_le_norm x.1)
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun i _ => (h3 i).const_mul _]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, h2]
    exact Finset.sum_congr rfl fun i _ => by rw [h f f.continuous i]
  -- approximation
  have h4 : ∀ ε > 0, |∫ x, f x.1 * g x.2 ∂κ₁ - ∫ x, f x.1 * g x.2 ∂κ₂| ≤
      ε * (‖f‖ * κ₁.real Set.univ + ‖f‖ * κ₂.real Set.univ) := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 g.toContinuousMap ε hε
    have h5 : ∀ y : Set.Icc (-1 : ℝ) 1, |p.eval (y : ℝ) - g y| ≤ ε := fun y => by
      have := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn _ - g.toContinuousMap) y
      exact this.trans hp.le
    have h6 : ∀ (κ : Measure (E × Set.Icc (-1 : ℝ) 1)) [IsFiniteMeasure κ],
        |∫ x, f x.1 * p.eval (x.2 :
          ℝ) ∂κ - ∫ x, f x.1 * g x.2 ∂κ| ≤ ε * (‖f‖ * κ.real Set.univ) := by
      intro κ _
      have i1 : Integrable (fun x : E × Set.Icc (-1 : ℝ) 1 => f x.1 * p.eval (x.2 : ℝ)) κ := by
        have hc : Continuous fun x : E × Set.Icc (-1 : ℝ) 1 => f x.1 * p.eval (x.2 : ℝ) :=
          (f.continuous.comp continuous_fst).mul
            (p.continuous.comp (continuous_subtype_val.comp continuous_snd))
        obtain ⟨C, hC⟩ := (isCompact_univ (X := E × Set.Icc (-1 :
          ℝ) 1)).exists_bound_of_continuousOn
          hc.continuousOn
        exact Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun x => hC x
          (Set.mem_univ _))
      have i2 : Integrable (fun x : E × Set.Icc (-1 : ℝ) 1 => f x.1 * g x.2) κ := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖f‖ * ‖g‖)
          (ae_of_all _ fun x => ?_)
        rw [norm_mul]
        exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _)
          (norm_nonneg _)
      rw [← integral_sub i1 i2]
      have h7 := norm_integral_le_of_norm_le_const (μ := κ) (C := ‖f‖ * ε)
        (f := fun x : E × Set.Icc (-1 : ℝ) 1 => f x.1 * p.eval (x.2 : ℝ) - f x.1 * g x.2)
        (ae_of_all _ fun x => by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (f.norm_coe_le_norm _) (h5 x.2) (norm_nonneg _) (norm_nonneg _))
      rw [Real.norm_eq_abs] at h7
      refine h7.trans_eq (by ring)
    have a1 := h6 κ₁
    have a2 := h6 κ₂
    rw [h1 p] at a1
    have := abs_sub_le (∫ x, f x.1 * g x.2 ∂κ₁) (∫ x, f x.1 * p.eval (x.2 : ℝ) ∂κ₂)
      (∫ x, f x.1 * g x.2 ∂κ₂)
    rw [abs_sub_comm] at a1
    rw [mul_add]
    linarith
  set c := ‖f‖ * κ₁.real Set.univ + ‖f‖ * κ₂.real Set.univ with hc
  have hc0 : 0 ≤ c := by positivity
  have h8 : |∫ x, f x.1 * g x.2 ∂κ₁ - ∫ x, f x.1 * g x.2 ∂κ₂| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    refine (h4 (ε / (c + 1)) (by positivity)).trans ?_
    rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h8 (abs_nonneg _)))

end Extension

section LimitLaw

/-- **Limits of asymptotically exchangeable laws.** Every sequence of laws of positive semidefinite
arrays that are asymptotically exchangeable and satisfy the Ghirlanda–Guerra identities in the
limit has a limit point that satisfies them exactly. -/
private theorem exists_limit_law (μs : ℕ → ProbabilityMeasure Arr)
    (hcl : ∀ i, ∀ᵐ R ∂(μs i : Measure Arr), (∀ a b, (R a b : ℝ) = R b a) ∧
      (∀ a, (R a a : ℝ) = 1) ∧ ∀ (n : ℕ) (c : ℕ → ℝ),
        0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, c a * c b * (R a b : ℝ))
    (hex : ∀ ρ : ℕ → ℕ, Function.Injective ρ → ∀ n, ∀ f : Arr → ℝ, Continuous f → DepOn n f →
      ∀ᶠ i in atTop, ∫ R, f (Arr.perm ρ R) ∂(μs i : Measure Arr) = ∫ R, f R ∂(μs i : Measure Arr))
    (hgg : ∀ n p, p < n → ∀ f : Arr → ℝ, Continuous f → (∀ R, |f R| ≤ 1) → DepOn n f → ∀ q : ℕ,
      Tendsto (fun i => (n : ℝ) * ∫ R, f R * (R p n : ℝ) ^ (q + 1) ∂(μs i : Measure Arr) -
        ((∫ R, f R ∂(μs i : Measure Arr)) * ∫ R, (R 0 1 : ℝ) ^ (q + 1) ∂(μs i : Measure Arr) +
          ∑ l ∈ (Finset.range n).erase p, ∫ R, f R * (R p l : ℝ) ^ (q + 1) ∂(μs i : Measure Arr)))
        atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure Arr, GGArray (μ : Measure Arr) ∧ ∃ F : Filter ℕ, F.NeBot ∧ F ≤ atTop ∧
      ∀ g : Arr → ℝ, Continuous g →
        Tendsto (fun i => ∫ R, g R ∂(μs i : Measure Arr)) F (𝓝 (∫ R, g R ∂(μ : Measure Arr))) := by
  set F : Ultrafilter ℕ := hyperfilter ℕ with hF
  have hFle : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  set μ : ProbabilityMeasure Arr := (F.map μs).lim with hμ
  have hlim : Tendsto μs F (𝓝 μ) := (F.map μs).le_nhds_lim
  have hint : ∀ g : Arr → ℝ, Continuous g →
      Tendsto (fun i => ∫ R, g R ∂(μs i : Measure Arr)) F (𝓝 (∫ R, g R ∂(μ : Measure Arr))) := by
    intro g hg
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
      (BoundedContinuousFunction.mkOfCompact ⟨g, hg⟩)
  have hce : ∀ i j, Continuous fun R : Arr => (R i j : ℝ) := fun i j =>
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  have hinteg : ∀ g : Arr → ℝ, Continuous g → Integrable g (μ : Measure Arr) := by
    intro g hg
    obtain ⟨C, hC⟩ := (isCompact_univ (X := Arr)).exists_bound_of_continuousOn hg.continuousOn
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun R => hC R (Set.mem_univ _))
  -- the closed conditions
  have hclosed : ∀ᵐ R ∂(μ : Measure Arr), (∀ a b, (R a b : ℝ) = R b a) ∧
      (∀ a, (R a a : ℝ) = 1) ∧ ∀ (n : ℕ) (c : ℕ → ℝ),
        0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, c a * c b * (R a b : ℝ) := by
    set D : Set Arr := {R | (∀ a b, (R a b : ℝ) = R b a) ∧
      (∀ a, (R a a : ℝ) = 1) ∧ ∀ (n : ℕ) (c : ℕ → ℝ),
        0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, c a * c b * (R a b : ℝ)} with hD
    have h1 : IsClosed D := by
      have e : D = (⋂ a, ⋂ b, {R : Arr | (R a b : ℝ) = R b a}) ∩ ((⋂ a, {R : Arr | (R a a :
        ℝ) = 1}) ∩
          ⋂ n : ℕ, ⋂ c : ℕ → ℝ, {R : Arr | 0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n,
            c a * c b * (R a b : ℝ)}) := by
        ext R; simp [hD]
      rw [e]
      refine (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (hce a b)
        (hce b a)).inter
        ((isClosed_iInter fun a => isClosed_eq (hce a a) continuous_const).inter
          (isClosed_iInter fun n => isClosed_iInter fun c => isClosed_le continuous_const
            (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
              continuous_const.mul (hce a b))))
    have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim h1
    have h3 : ∀ i, (μs i : Measure Arr) D = 1 := fun i => by
      rw [← prob_compl_eq_zero_iff h1.measurableSet]
      exact hcl i
    simp only [h3, limsup_const] at h2
    have h4 : (μ : Measure Arr) D = 1 := le_antisymm prob_le_one h2
    exact (prob_compl_eq_zero_iff h1.measurableSet).2 h4
  refine ⟨μ, ⟨hclosed.mono fun R h => h.1, hclosed.mono fun R h => h.2.1,
    hclosed.mono fun R h => h.2.2, fun ρ hρ => ⟨measurable_perm ρ, ?_⟩, ?_⟩, F, inferInstance, hFle,
    hint⟩
  · -- exchangeability
    have hcρ : Continuous (Arr.perm ρ) := continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply _).comp (continuous_apply _)
    have : IsProbabilityMeasure ((μ : Measure Arr).map (Arr.perm ρ)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_perm ρ).aemeasurable).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_perm ρ).aemeasurable f.continuous.aestronglyMeasurable]
    have h1 : ∀ n, ∫ R, f (extA n (resA n (Arr.perm ρ R))) ∂(μ : Measure Arr) =
        ∫ R, f (extA n (resA n R)) ∂(μ : Measure Arr) := by
      intro n
      have hc : Continuous fun R => f (extA n (resA n R)) :=
        f.continuous.comp ((continuous_extA n).comp (continuous_resA n))
      have h2 := hint _ (hc.comp hcρ)
      have h3 := hint _ hc
      exact tendsto_nhds_unique (h2.congr' (hFle (hex ρ hρ n _ hc (depOn_ext n f)))) h3
    have h4 : ∀ S : Arr → Arr, Continuous S → Tendsto (fun n =>
        ∫ R, f (extA n (resA n (S R))) ∂(μ : Measure Arr)) atTop (𝓝 (∫ R, f (S R) ∂(μ :
          Measure Arr))) := by
      intro S hS
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
        (integrable_const _) (fun n => ae_of_all _ fun R => f.norm_coe_le_norm _)
        (ae_of_all _ fun R => (f.continuous.tendsto _).comp (tendsto_extA (S R)))
      exact (f.continuous.comp ((continuous_extA n).comp
        ((continuous_resA n).comp hS))).aestronglyMeasurable
    refine tendsto_nhds_unique (h4 (Arr.perm ρ) hcρ) ?_
    simp only [h1]
    exact h4 id continuous_id
  · -- the identities
    intro n p hp f hf ⟨C, hC⟩ hdep A hA
    set ν : Measure Arr := (μ : Measure Arr) with hν
    set E := Fin n → Fin n → Set.Icc (-1 : ℝ) 1 with hE
    have hnpos : 0 < n := by omega
    -- exact identities for continuous functions and powers
    have k1 : ∀ φ : E → ℝ, Continuous φ → ∀ q : ℕ, (n : ℝ) * ∫ R, φ (resA n R) * (R p n :
      ℝ) ^ q ∂ν =
        (∫ R, φ (resA n R) ∂ν) * ∫ R, (R 0 1 : ℝ) ^ q ∂ν +
          ∑ l ∈ (Finset.range n).erase p, ∫ R, φ (resA n R) * (R p l : ℝ) ^ q ∂ν := by
      intro φ hφ q
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · simp only [pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 hp), Finset.card_range,
          nsmul_eq_mul, Nat.cast_sub hnpos]
        push_cast
        ring
      obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      obtain ⟨K, hK⟩ := (isCompact_univ (X := E)).exists_bound_of_continuousOn hφ.continuousOn
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (fun _ _ => ⟨0, by constructor <;> norm_num⟩)
        (Set.mem_univ _))
      have hKp : 0 < K + 1 := by positivity
      set ψ : Arr → ℝ := fun R => (K + 1)⁻¹ * φ (resA n R) with hψ
      have hψc : Continuous ψ := continuous_const.mul (hφ.comp (continuous_resA n))
      have hψ1 : ∀ R, |ψ R| ≤ 1 := fun R => by
        rw [hψ]
        simp only [abs_mul, abs_inv, abs_of_pos hKp]
        rw [inv_mul_le_iff₀ hKp, mul_one]
        have := hK (resA n R) (Set.mem_univ _)
        rw [Real.norm_eq_abs] at this
        linarith
      have hψd : DepOn n ψ := fun R R' h => by
        have h1 : resA n R = resA n R' := by
          funext i j
          exact h i i.2 j j.2
        simp only [hψ, h1]
      have h5 := (hgg n p hp ψ hψc hψ1 hψd q).mono_left hFle
      have h6 : Tendsto (fun i => (n : ℝ) * ∫ R, ψ R * (R p n : ℝ) ^ (q + 1) ∂(μs i : Measure Arr) -
          ((∫ R, ψ R ∂(μs i : Measure Arr)) * ∫ R, (R 0 1 : ℝ) ^ (q + 1) ∂(μs i : Measure Arr) +
          ∑ l ∈ (Finset.range n).erase p, ∫ R, ψ R * (R p l : ℝ) ^ (q + 1) ∂(μs i : Measure Arr)))
          F (𝓝 ((n : ℝ) * ∫ R, ψ R * (R p n : ℝ) ^ (q + 1) ∂ν -
          ((∫ R, ψ R ∂ν) * ∫ R, (R 0 1 : ℝ) ^ (q + 1) ∂ν +
          ∑ l ∈ (Finset.range n).erase p, ∫ R, ψ R * (R p l : ℝ) ^ (q + 1) ∂ν))) :=
        ((hint _ (hψc.mul ((hce p n).pow _))).const_mul _).sub
          (((hint _ hψc).mul (hint _ ((hce 0 1).pow _))).add
            (tendsto_finsetSum _ fun l _ => hint _ (hψc.mul ((hce p l).pow _))))
      have h7 := sub_eq_zero.1 (tendsto_nhds_unique h6 h5)
      have h8 : ∀ l, ∫ R, ψ R * (R p l : ℝ) ^ (q + 1) ∂ν =
          (K + 1)⁻¹ * ∫ R, φ (resA n R) * (R p l : ℝ) ^ (q + 1) ∂ν := fun l => by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun R => by simp only [hψ]; ring)
      have h9 : ∫ R, ψ R ∂ν = (K + 1)⁻¹ * ∫ R, φ (resA n R) ∂ν := integral_const_mul _ _
      simp only [h8, h9] at h7
      rw [← Finset.mul_sum] at h7
      have h10 := congrArg (fun x => (K + 1) * x) h7
      have e1 : ∀ x : ℝ, (K + 1) * ((K + 1)⁻¹ * x) = x := fun x => by
        rw [← mul_assoc, mul_inv_cancel₀ hKp.ne', one_mul]
      rw [mul_add, e1, mul_left_comm, e1, mul_assoc, e1] at h10
      exact h10
    -- the two measures
    have hmr : Measurable (resA n) := (continuous_resA n).measurable
    have hme : ∀ i j, Measurable fun R : Arr => R i j := fun i j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    set κ₁ : Measure (E × Set.Icc (-1 : ℝ) 1) := (n :
      ENNReal) • ν.map fun R => (resA n R, R p n) with hκ₁
    set κ₂ : Measure (E × Set.Icc (-1 : ℝ) 1) := (ν.map (resA n)).prod (ν.map fun R => R 0 1) +
      ∑ l ∈ (Finset.range n).erase p, ν.map fun R => (resA n R, R p l) with hκ₂
    have : IsProbabilityMeasure (ν.map (resA n)) :=
      (Measure.isProbabilityMeasure_map_iff hmr.aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ν.map fun R => R 0 1) :=
      (Measure.isProbabilityMeasure_map_iff (hme 0 1).aemeasurable).2 inferInstance
    have : ∀ l, IsProbabilityMeasure (ν.map fun R => (resA n R, R p l)) := fun l =>
      (Measure.isProbabilityMeasure_map_iff (hmr.prodMk (hme p l)).aemeasurable).2 inferInstance
    have : IsFiniteMeasure κ₁ := by
      rw [hκ₁]
      exact Measure.smul_finite _ (ENNReal.natCast_ne_top n)
    -- integrals of products of bounded measurable functions
    have k2 : ∀ (u : E → ℝ) (v : Set.Icc (-1 : ℝ) 1 → ℝ), Measurable u → Measurable v →
        (∃ a, ∀ x, |u x| ≤ a) → (∃ a, ∀ x, |v x| ≤ a) →
        ∫ x, u x.1 * v x.2 ∂κ₁ = n * ∫ R, u (resA n R) * v (R p n) ∂ν ∧
        ∫ x, u x.1 * v x.2 ∂κ₂ = (∫ R, u (resA n R) ∂ν) * ∫ R, v (R 0 1) ∂ν +
          ∑ l ∈ (Finset.range n).erase p, ∫ R, u (resA n R) * v (R p l) ∂ν := by
      intro u v hu hv ⟨a, ha⟩ ⟨b, hb⟩
      have huv : Measurable fun x : E × Set.Icc (-1 : ℝ) 1 => u x.1 * v x.2 :=
        (hu.comp measurable_fst).mul (hv.comp measurable_snd)
      have hbd : ∀ x : E × Set.Icc (-1 : ℝ) 1, ‖u x.1 * v x.2‖ ≤ |a| * |b| := fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul ((ha _).trans (le_abs_self a)) ((hb _).trans (le_abs_self b))
          (abs_nonneg _) (abs_nonneg _)
      have hi : ∀ (κ : Measure (E × Set.Icc (-1 : ℝ) 1)) [IsFiniteMeasure κ],
          Integrable (fun x : E × Set.Icc (-1 : ℝ) 1 => u x.1 * v x.2) κ := fun κ _ =>
        Integrable.of_bound huv.aestronglyMeasurable _ (ae_of_all _ hbd)
      constructor
      · rw [hκ₁, integral_smul_measure, integral_map (hmr.prodMk (hme p n)).aemeasurable
          huv.aestronglyMeasurable]
        simp
      · rw [hκ₂, integral_add_measure (hi _) (integrable_finsetSum_measure.2 fun l _ => hi _),
          integral_finsetSum_measure fun l _ => hi _, integral_prod_mul,
          integral_map hmr.aemeasurable hu.aestronglyMeasurable,
          integral_map (hme 0 1).aemeasurable hv.aestronglyMeasurable]
        congr 1
        exact Finset.sum_congr rfl fun l _ =>
          integral_map (hmr.prodMk (hme p l)).aemeasurable huv.aestronglyMeasurable
    have k3 : κ₁ = κ₂ := by
      refine ext_of_powers fun φ hφ q => ?_
      obtain ⟨K, hK⟩ := (isCompact_univ (X := E)).exists_bound_of_continuousOn hφ.continuousOn
      obtain ⟨h1, h2⟩ := k2 φ (fun y => (y :
        ℝ) ^ q) hφ.measurable (measurable_subtype_coe.pow_const q)
        ⟨K, fun x => hK x (Set.mem_univ _)⟩ ⟨1, fun x => by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 x.2)⟩
      rw [h1, h2]
      exact k1 φ hφ q
    -- conclusion
    obtain ⟨h1, h2⟩ := k2 (fun x => f (extA n x)) (fun y => ind A y)
      (hf.comp (continuous_extA n).measurable) ((measurable_ind hA).comp measurable_subtype_coe)
      ⟨C, fun x => hC _⟩ ⟨1, fun x => by
        rw [abs_of_nonneg (ind_nonneg A _)]; exact ind_le_one A _⟩
    rw [k3, h2] at h1
    simp only [← hdep.eq_ext] at h1
    rw [← h1]
    congr 2
    have h3 : (fun R : Arr => ind A (R 0 1 : ℝ)) =
        Set.indicator {R : Arr | (R 0 1 : ℝ) ∈ A} 1 := by
      funext R
      by_cases h : (R 0 1 : ℝ) ∈ A
      · rw [ind_of_mem h, Set.indicator_of_mem (by exact h), Pi.one_apply]
      · rw [ind_of_notMem h, Set.indicator_of_notMem (by exact h)]
    rw [h3]
    exact integral_indicator_one (measurable_entry 0 1 hA)

end LimitLaw

/-! ### The fields of the Hamiltonians -/

section Fields

variable {N P : ℕ}

/-- The overlap of two configurations. -/
private noncomputable def ovl (σ τ : Fin N → Bool) : ℝ := (∑ i, spin (σ i) * spin (τ i)) / N

/-- The monomials of degrees `1, …, P` in the normalised spins, with coefficients `lam`. -/
private noncomputable def pvec (lam : Fin P → ℝ) (σ : Fin N → Bool)
    (x : Σ p : Fin P, (Fin (p.1 + 1) → Fin N)) : ℝ :=
  lam x.1 * ∏ j, (spin (σ (x.2 j)) / Real.sqrt N)

/-- The energy of the external field. -/
private noncomputable def cfld (h : ℝ) (σ : Fin N → Bool) : ℝ := h * ∑ i, spin (σ i)

/-- The expected log-partition function of the mixed Hamiltonian with coefficients `lam`. -/
private noncomputable def phi (h : ℝ) (N : ℕ) (lam : Fin P → ℝ) : ℝ :=
  fe (cfld h) (pvec (N := N) lam)

private theorem spin_sq (b : Bool) : spin b * spin b = 1 := by cases b <;> simp [spin]

private theorem abs_spin (b : Bool) : |spin b| = 1 := by cases b <;> simp [spin]

private theorem ovl_comm (σ τ : Fin N → Bool) : ovl σ τ = ovl τ σ := by
  simp only [ovl, mul_comm]

private theorem ovl_self (hN : 0 < N) (σ : Fin N → Bool) : ovl σ σ = 1 := by
  have h : (N : ℝ) ≠ 0 := by positivity
  simp [ovl, spin_sq, h]

private theorem abs_ovl_le (σ τ : Fin N → Bool) : |ovl σ τ| ≤ 1 := by
  rw [ovl, abs_div, Nat.abs_cast]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg N)
  simp [abs_mul, abs_spin]

private theorem ovl_eq_sum (σ τ : Fin N → Bool) :
    ovl σ τ = ∑ i, spin (σ i) / Real.sqrt N * (spin (τ i) / Real.sqrt N) := by
  rw [ovl, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg N)]

private theorem dotp_pvec (lam lam' : Fin P → ℝ) (σ τ : Fin N → Bool) :
    dotp (pvec lam σ) (pvec lam' τ) = ∑ p, lam p * lam' p * ovl σ τ ^ (p.1 + 1) := by
  rw [dotp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ovl_eq_sum, Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [pvec]
  rw [Finset.prod_mul_distrib]
  ring

private theorem dotp_pvec_single (lam : Fin P → ℝ) (p : Fin P) (σ τ : Fin N → Bool) :
    dotp (pvec lam σ) (pvec (Pi.single p 1) τ) = lam p * ovl σ τ ^ (p.1 + 1) := by
  rw [dotp_pvec, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [Pi.single_eq_of_ne hq]
  · simp

private theorem pvec_add_smul (lam : Fin P → ℝ) (p : Fin P) (t : ℝ) (σ : Fin N → Bool) :
    pvec (lam + t • Pi.single p 1) σ = pvec lam σ + t • pvec (Pi.single p 1) σ := by
  funext x
  simp only [pvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dotp_pvec_self_le (hN : 0 < N) {lam : Fin P → ℝ} {L : ℝ}
    (hL : ∑ p, lam p ^ 2 ≤ L ^ 2) (σ : Fin N → Bool) :
    dotp (pvec lam σ) (pvec lam σ) ≤ L ^ 2 := by
  rw [dotp_pvec]
  simpa [ovl_self hN, ← sq] using hL

/-- Two mixed Hamiltonians with the same external field `h` and close covariances have close
expected log-partition functions `phi`. -/
private theorem phi_compare (h : ℝ) (N : ℕ) {P' : ℕ} (lam : Fin P → ℝ) (lam' : Fin P' → ℝ) {δ : ℝ}
    (hδ : ∀ r : ℝ, |r| ≤ 1
      → |∑ p, lam p ^ 2 * r ^ (p.1 + 1) - ∑ p, lam' p ^ 2 * r ^ (p.1 + 1)| ≤ δ) :
    |phi h N lam - phi h N lam'| ≤ 3 * δ := by
  refine comparison_linear (cfld h) (pvec lam) (pvec lam') fun σ τ => ?_
  rw [dotp_pvec, dotp_pvec]
  simpa only [sq] using hδ _ (abs_ovl_le σ τ)

/-- The disorder-averaged Gibbs mean of a monomial perturbation field equals its coupling
coefficient times `1 - E[R ^ (p.val + 1)]`. -/
private theorem gmean_pvec (hN : 0 < N) (h : ℝ) (lam : Fin P → ℝ) (p : Fin P) {M : ℕ} {z o : Fin M}
    (hz : z.1 = 0) (ho : o.1 = 1) :
    gmean (cfld h) (pvec lam) (pvec (N := N) (Pi.single p 1)) =
      lam p * (1 - ∑ σ : Fin M → Fin N → Bool, aw (cfld h) (pvec lam) σ *
        ovl (σ o) (σ z) ^ (p.1 + 1)) := by
  have h3 := ibp_replicas (M := M) (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1))
    (C := fun σ τ : Fin N
      → Bool => ovl σ τ ^ (p.1 + 1)) (dotp_pvec_single lam p) (n := 1) (p := z) (q := o)
    (by omega) ho (f := fun _ => 1) (fun _ _ _ _ => rfl)
  have h4 : Finset.univ.filter (fun l : Fin M => l.1 < 1) = {z} := by
    ext l
    simp [Fin.ext_iff, hz]
  simp only [h4, Finset.sum_singleton, one_mul, ovl_self hN, one_pow, mul_one, Nat.cast_one,
    sum_aw] at h3
  rw [← h3, gmean]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  exact (sum_wt_marginal (ham (cfld h) (pvec lam) g) z
    fun s => dotp (pvec (Pi.single p 1) s) g).symm

/-! ### The Hamiltonian of the Sherrington–Kirkpatrick model -/

/-- The coefficients of the Hamiltonian in the couplings. -/
private noncomputable def skvec (β : ℝ) (N : ℕ) (σ : Fin N → Bool) (x : Fin N × Fin N) : ℝ :=
  if x.1 < x.2 then -(β / Real.sqrt N) * (spin (σ x.1) * spin (σ x.2)) else 0

private theorem map_coupling (N : ℕ) :
    (couplingLaw N).map (fun g (x : Fin N × Fin N) => g x.1 x.2) = stdG (Fin N × Fin N) := by
  have h := Measure.infinitePi_map_curry_symm (ι := Fin N) (κ := Fin N)
    (fun _ _ => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

private theorem mul_freeEnergy (β h : ℝ) (hN : 0 < N) :
    N * freeEnergy β h N = fe (cfld h) (skvec β N) := by
  have h0 : (N : ℝ) ≠ 0 := by positivity
  rw [freeEnergy, ← mul_assoc, mul_one_div_cancel h0, one_mul, fe, ← map_coupling, integral_map
    (measurable_pi_iff.2 fun x => (measurable_pi_apply x.2).comp
      (measurable_pi_apply x.1)).aemeasurable ((integrable_lse_ham (cfld h)
        (skvec β N)).aestronglyMeasurable.mono_ac
      (by rw [map_coupling]))]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [lse]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [ham, cfld, add_comm, hamiltonian, dotp, Fintype.sum_prod_type]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [skvec, hij, ite_true]
    ring
  · simp [skvec, hij]

private theorem dotp_skvec (β : ℝ) (hN : 0 < N) (σ τ : Fin N → Bool) :
    dotp (skvec β N σ) (skvec β N τ) = β ^ 2 * N / 2 * ovl σ τ ^ 2 - β ^ 2 / 2 := by
  have h0 : (N : ℝ) ≠ 0 := by positivity
  set u : Fin N → ℝ := fun i => spin (σ i) * spin (τ i) with hu
  have hu2 : ∀ i, u i * u i = 1 := fun i => by
    have h1 := spin_sq (σ i)
    have h2 := spin_sq (τ i)
    calc u i * u i = (spin (σ i) * spin (σ i)) * (spin (τ i) * spin (τ i)) := by
          simp only [hu]; ring
      _ = 1 := by rw [h1, h2, one_mul]
  set T : ℝ := ∑ i, ∑ j, if i < j then u i * u j else 0 with hT
  have h1 : (∑ i, u i) ^ 2 = 2 * T + N := by
    have e1 : (∑ i, u i) ^ 2 = ∑ i, ∑ j, ((if i < j then u i * u j else 0) +
        (if j < i then u j * u i else 0) + if i = j then u i * u i else 0) := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij, hij.not_gt, hij.ne]
      · simp [hij]
      · simp [hij, hij.not_gt, hij.ne', mul_comm]
    have e2 : ∑ i, ∑ j, (if j < i then u j * u i else 0) = T := by
      rw [Finset.sum_comm]
    have e3 : ∑ i, ∑ j, (if i = j then u i * u i else 0) = (N : ℝ) := by
      simp [hu2]
    rw [e1]
    simp only [Finset.sum_add_distrib]
    rw [e2, e3, ← hT]
    ring
  have h2 : dotp (skvec β N σ) (skvec β N τ) = β ^ 2 / N * T := by
    rw [dotp, Fintype.sum_prod_type, hT, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [skvec, hij, ite_true, hu]
      have h3 : (β / Real.sqrt N) * (β / Real.sqrt N) = β ^ 2 / N := by
        rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg N), sq]
      rw [← h3]
      ring
    · simp [skvec, hij]
  have h3 : ovl σ τ = (∑ i, u i) / N := rfl
  have h4 : T = ((∑ i, u i) ^ 2 - N) / 2 := by linarith
  rw [h2, h3, h4]
  field_simp

/-- The free energy of the model is close to that of a mixed Hamiltonian with a close covariance. -/
private theorem sk_compare (β h : ℝ) (hN : 0 < N) (lam : Fin P → ℝ) {δ : ℝ}
    (hδ : ∀ r : ℝ, |r| ≤ 1 →
      |β ^ 2 * N / 2 * r ^ 2 - β ^ 2 / 2 - ∑ p, lam p ^ 2 * r ^ (p.1 + 1)| ≤ δ) :
    |N * freeEnergy β h N - phi h N lam| ≤ 3 * δ := by
  rw [mul_freeEnergy β h hN]
  refine comparison_linear (cfld h) (skvec β N) (pvec lam) fun σ τ => ?_
  rw [dotp_pvec, dotp_skvec β hN]
  simpa only [sq] using hδ _ (abs_ovl_le σ τ)

end Fields

/-! ### The cavity term -/

section Cavity

variable {S ι κ : Type*} [Fintype S] [Nonempty S] [Fintype ι] [Fintype κ]

private theorem abs_log_cosh_sub_le (h x : ℝ) :
    |Real.log (Real.cosh (h + x)) - Real.log (Real.cosh (h + 0))| ≤ |x| := by
  have key : ∀ u v : ℝ, Real.log (Real.cosh (u + v)) ≤ Real.log (Real.cosh u) + |v| := by
    intro u v
    rw [← Real.log_exp |v|, ← Real.log_mul (Real.cosh_pos u).ne' (Real.exp_pos _).ne']
    refine Real.log_le_log (Real.cosh_pos _) ?_
    rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add]
    have h1 := Real.exp_le_exp.2 (le_abs_self v)
    have h2 := Real.exp_le_exp.2 (neg_le_abs v)
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-u)).le
    linarith
  have h1 := key h x
  have h2 := key (h + x) (-x)
  rw [add_neg_cancel_right, abs_neg] at h2
  rw [add_zero, abs_le]
  constructor <;> linarith

/-- The logarithm of the Gibbs mean of `cosh (h + ⟨b, z⟩)`. -/
private noncomputable def cavf (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ)
    (g : ι ⊕ κ → ℝ) : ℝ :=
  lse (fun s => ham c a (fun i => g (Sum.inl i)) s +
    Real.log (Real.cosh (h + dotp (b s) fun j => g (Sum.inr j)))) -
      lse (ham c a fun i => g (Sum.inl i))

/-- The cavity term. -/
private noncomputable def cav (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ) : ℝ :=
  ∫ g, cavf c a h b g ∂stdG (ι ⊕ κ)

omit [Fintype S] [Nonempty S] in
private theorem ham_inl (c : S → ℝ) (a : S → ι → ℝ) (g : ι ⊕ κ → ℝ) :
    ham c a (fun i => g (Sum.inl i)) = ham c (fun s => Sum.elim (a s) (0 : κ → ℝ)) g := by
  funext s
  simp [ham, dotp_elim, dotp_zero_left]

private theorem integrable_lse_inl (c : S → ℝ) (a : S → ι → ℝ) :
    Integrable (fun g : ι ⊕ κ → ℝ => lse (ham c a fun i => g (Sum.inl i))) (stdG (ι ⊕ κ)) := by
  simp only [ham_inl]
  exact integrable_lse_ham _ _

private theorem integral_lse_inl (c : S → ℝ) (a : S → ι → ℝ) :
    ∫ g : ι ⊕ κ → ℝ, lse (ham c a fun i => g (Sum.inl i)) ∂stdG (ι ⊕ κ) = fe c a := by
  rw [integral_sum_split (integrable_lse_inl c a)]
  simp [fe]

/-- The mixed logarithm of the cavity as a log-partition function over the enlarged system. -/
private theorem lse_cavity (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ) (g : ι ⊕ κ → ℝ) :
    lse (fun x : Bool × S => c x.2 + h * spin x.1 +
      dotp (Sum.elim (a x.2) (spin x.1 • b x.2)) g) =
      lse (ham c a fun i => g (Sum.inl i)) + Real.log 2 + cavf c a h b g := by
  have h1 : lse (fun x : Bool × S => c x.2 + h * spin x.1 +
      dotp (Sum.elim (a x.2) (spin x.1 • b x.2)) g) =
      Real.log 2 + lse (fun s => ham c a (fun i => g (Sum.inl i)) s +
        Real.log (Real.cosh (h + dotp (b s) fun j => g (Sum.inr j)))) := by
    unfold lse
    rw [← Real.log_mul two_ne_zero (sum_exp_pos _).ne']
    congr 1
    rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_bool, Real.exp_add _ (Real.log _), Real.exp_log (Real.cosh_pos _), Real.cosh_eq]
    simp only [dotp_elim, dotp_smul_left, ham, spin, ite_true, Bool.false_eq_true, ite_false]
    set A := dotp (a s) fun i => g (Sum.inl i)
    set B := dotp (b s) fun j => g (Sum.inr j)
    have e1 : c s + h * 1 + (A + 1 * B) = (c s + A) + (h + B) := by ring
    have e2 : c s + h * -1 + (A + -1 * B) = (c s + A) + -(h + B) := by ring
    rw [e1, e2, Real.exp_add _ (h + B), Real.exp_add _ (-(h + B))]
    generalize Real.exp (h + B) = v
    generalize Real.exp (-(h + B)) = w
    ring
  rw [h1, cavf]
  ring

private theorem integrable_cavf (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ) :
    Integrable (cavf c a h b) (stdG (ι ⊕ κ)) := by
  have h1 := (lin_growth (fun x : Bool × S => c x.2 + h * spin x.1)
    fun x => Sum.elim (a x.2) (spin x.1 • b x.2)).sub
      ((integrable_lse_inl (κ := κ) c a).add (integrable_const (Real.log 2)))
  refine h1.congr (ae_of_all _ fun g => ?_)
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [lse_cavity]
  ring

/-- **The cavity identity.** -/
private theorem fe_cavity (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ) :
    fe (fun x : Bool × S => c x.2 + h * spin x.1) (fun x => Sum.elim (a x.2) (spin x.1 • b x.2)) =
      fe c a + Real.log 2 + cav c a h b := by
  have h1 : fe (fun x : Bool × S => c x.2 + h * spin x.1)
      (fun x => Sum.elim (a x.2) (spin x.1 • b x.2)) = ∫ g, (lse (ham c a fun i => g (Sum.inl i)) +
        Real.log 2 + cavf c a h b g) ∂stdG (ι ⊕ κ) :=
    integral_congr_ae (ae_of_all _ fun g => lse_cavity c a h b g)
  have h2 := integral_add ((integrable_lse_inl (κ := κ) c a).add (integrable_const (Real.log 2)))
    (integrable_cavf c a h b)
  have h3 := integral_add (integrable_lse_inl (κ := κ) c a) (integrable_const (Real.log 2))
  simp only [Pi.add_apply] at h2
  rw [h1, h2, h3, integral_lse_inl]
  simp [cav]

private theorem cav_nonneg (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ) :
    0 ≤ cav c a h b := by
  refine integral_nonneg fun g => ?_
  have h1 := lse_ge (fun s => ham c a (fun i => g (Sum.inl i)) s +
    Real.log (Real.cosh (h + dotp (b s) fun j => g (Sum.inr j)))) (ham c a fun i => g (Sum.inl i))
  have h2 : 0 ≤ ∑ s, sm (ham c a fun i => g (Sum.inl i)) s *
      ((fun s => ham c a (fun i => g (Sum.inl i)) s +
        Real.log (Real.cosh (h + dotp (b s) fun j => g (Sum.inr j)))) s -
          ham c a (fun i => g (Sum.inl i)) s) := by
    refine Finset.sum_nonneg fun s _ => mul_nonneg (sm_nonneg _ _) ?_
    simp only [add_sub_cancel_left]
    exact log_cosh_nonneg _
  change 0 ≤ cavf c a h b g
  unfold cavf
  linarith

/-- Jensen's inequality for replica averages. -/
private theorem jensen_replicas {M M' : ℕ} (w u : S → ℝ) (p : Fin (M + 1) → Fin M') :
    ∑ σ : Fin M' → S, wt w σ * ((lse fun l => u (σ (p l))) - Real.log (M + 1 : ℕ)) ≤
      lse (fun s => w s + u s) - lse w := by
  have hM : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  have h1 : Real.exp (lse (fun s => w s + u s) - lse w) =
      ∑ σ : Fin M' → S, wt w σ * ((∑ l, Real.exp (u (σ (p l)))) / (M + 1 : ℕ)) := by
    rw [← sum_sm_exp]
    have h2 : ∀ σ : Fin M' → S, wt w σ * ((∑ l, Real.exp (u (σ (p l)))) / (M + 1 : ℕ)) =
        (∑ l, wt w σ * Real.exp (u (σ (p l)))) / (M + 1 : ℕ) := fun σ => by
      rw [← Finset.mul_sum, mul_div_assoc]
    simp only [h2]
    rw [← Finset.sum_div, Finset.sum_comm]
    have h3 : ∀ l : Fin (M + 1), ∑ σ : Fin M' → S, wt w σ * Real.exp (u (σ (p l))) =
        ∑ s, sm w s * Real.exp (u s) := fun l =>
      sum_wt_marginal w (p l) fun s => Real.exp (u s)
    simp only [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hM.ne']
  have h4 := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := wt w)
    (p := fun σ : Fin M' → S => (∑ l, Real.exp (u (σ (p l)))) / ((M + 1 : ℕ) : ℝ))
    (fun σ _ => wt_nonneg w σ) (sum_wt w)
    (fun σ _ => div_pos (sum_exp_pos fun l => u (σ (p l))) hM)
  simp only [smul_eq_mul] at h4
  rw [← h1, Real.log_exp] at h4
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)) h4
  rw [Real.log_div (sum_exp_pos fun l => u (σ (p l))).ne' hM.ne', lse]

/-- The logarithm of the average of `cosh (h + ⟨b, z⟩)` over finitely many points. -/
private noncomputable def repl (h : ℝ) (b : S → κ → ℝ) {M : ℕ} (τ : Fin (M + 1) → S)
    (z : κ → ℝ) : ℝ :=
  lse (fun l => Real.log (Real.cosh (h + dotp (b (τ l)) z))) - Real.log (M + 1 : ℕ)

omit [Fintype S] [Nonempty S] in
private theorem integrable_repl (h : ℝ) (b : S → κ → ℝ) {M : ℕ} (τ : Fin (M + 1) → S) :
    Integrable (fun z => lse fun l => Real.log (Real.cosh (h + dotp (b (τ l)) z))) (stdG κ) :=
  integrable_lse (F := fun (_ : Fin (M + 1)) x => Real.log (Real.cosh (h + x)))
    (fun _ => continuous_log_cosh.comp (continuous_const.add continuous_id))
    (fun _ x => abs_log_cosh_sub_le h x) fun l => b (τ l)

omit [Fintype S] [Nonempty S] in
private theorem integral_repl (h : ℝ) (b : S → κ → ℝ) {M : ℕ} (τ : Fin (M + 1) → S) :
    ∫ z, repl h b τ z ∂stdG κ = lamG h fun l => b (τ l) := by
  unfold repl lamG
  rw [integral_sub (integrable_repl h b τ) (integrable_const _)]
  simp

omit [Fintype S] [Nonempty S] in
private theorem integrable_repl_inr (h : ℝ) (b : S → κ → ℝ) {M : ℕ} (τ : Fin (M + 1) → S) :
    Integrable (fun g : ι ⊕ κ → ℝ => repl h b τ fun j => g (Sum.inr j)) (stdG (ι ⊕ κ)) := by
  have h1 := (integrable_repl h (fun s => Sum.elim (0 : ι → ℝ) (b s)) τ).sub
    (integrable_const (Real.log (M + 1 : ℕ)))
  refine h1.congr (ae_of_all _ fun g => ?_)
  simp only [Pi.sub_apply, repl, dotp_elim, dotp_zero_left, zero_add]

private theorem integrable_wt_repl (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ) {M M' : ℕ}
    (p : Fin (M + 1) → Fin M') (σ : Fin M' → S) : Integrable (fun g : ι ⊕ κ → ℝ =>
      wt (ham c a fun i => g (Sum.inl i)) σ * repl h b (fun l => σ (p l)) fun j => g (Sum.inr j))
      (stdG (ι ⊕ κ)) := by
  have hcw : Continuous fun g : ι ⊕ κ → ℝ => wt (ham c a fun i => g (Sum.inl i)) σ :=
    (cont_wt_ham c a σ).comp (continuous_pi fun i => continuous_apply (Sum.inl i))
  have hi := integrable_repl_inr (ι := ι) h b fun l => σ (p l)
  refine hi.norm.mono' (hcw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (ae_of_all _ fun g => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg _ _)]
  exact wt_le_one _ _

/-- **The cavity term is at least the mean of the cavity functional of finitely many replicas.** -/
private theorem lamG_le_cav (c : S → ℝ) (a : S → ι → ℝ) (h : ℝ) (b : S → κ → ℝ) {M M' : ℕ}
    (p : Fin (M + 1) → Fin M') :
    ∑ σ : Fin M' → S, aw c a σ * lamG h (fun l => b (σ (p l))) ≤ cav c a h b := by
  have hs : Integrable (fun g : ι ⊕ κ → ℝ => ∑ σ : Fin M' → S,
      wt (ham c a fun i => g (Sum.inl i)) σ * repl h b (fun l => σ (p l)) fun j => g (Sum.inr j))
      (stdG (ι ⊕ κ)) := integrable_finsetSum _ fun σ _ => integrable_wt_repl c a h b p σ
  have hj : ∀ g : ι ⊕ κ → ℝ, ∑ σ : Fin M' → S, wt (ham c a fun i => g (Sum.inl i)) σ *
      repl h b (fun l => σ (p l)) (fun j => g (Sum.inr j)) ≤ cavf c a h b g := fun g =>
    jensen_replicas (ham c a fun i => g (Sum.inl i))
      (fun s => Real.log (Real.cosh (h + dotp (b s) fun j => g (Sum.inr j)))) p
  have h1 : ∫ g : ι ⊕ κ → ℝ, ∑ σ : Fin M' → S, wt (ham c a fun i => g (Sum.inl i)) σ *
      repl h b (fun l => σ (p l)) (fun j => g (Sum.inr j)) ∂stdG (ι ⊕ κ) ≤ cav c a h b :=
    integral_mono hs (integrable_cavf c a h b) hj
  refine le_trans (le_of_eq ?_) h1
  rw [integral_sum_split hs, ← integral_sum_wt]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Sum.elim_inl, Sum.elim_inr]
  have hr : ∀ σ : Fin M' → S, Integrable (repl h b fun l => σ (p l)) (stdG κ) := fun σ =>
    (integrable_repl h b _).sub (integrable_const _)
  rw [integral_finsetSum _ fun σ _ => (hr σ).const_mul _]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul, integral_repl]

end Cavity

/-! ### Admissible parameters from the law of an overlap -/

section Parameters

variable {μ : Measure Arr} {β h : ℝ} {k : ℕ}

/-- The parameters `m` of the functional. -/
private noncomputable def mPar (μ : Measure Arr) (k i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ k then mpar μ k i else 1

/-- The parameters `q` of the functional. -/
private noncomputable def qPar (k i : ℕ) : ℝ := min (((i - 1 : ℕ) : ℝ) / k) 1

private theorem mpar_mono [IsFiniteMeasure μ] (k i : ℕ) : mpar μ k i ≤ mpar μ k (i + 1) := by
  refine measureReal_mono fun R hR => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hR ⊢
  refine hR.trans_le ?_
  push_cast
  gcongr
  linarith

private theorem mpar_le_one [IsProbabilityMeasure μ] (k i : ℕ) : mpar μ k i ≤ 1 := by
  unfold mpar
  exact measureReal_le_one

private theorem mpar_nonneg (k i : ℕ) : 0 ≤ mpar μ k i := measureReal_nonneg

private theorem qPar_of_le (hk : 0 < k) {i : ℕ} (hi : i ≤ k) : qPar k (i + 1) = i / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [qPar, Nat.add_sub_cancel, min_eq_left]
  rw [div_le_one hk']
  exact_mod_cast hi

private theorem qPar_last (hk : 0 < k) : qPar k (k + 2) = 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [qPar, min_eq_right]
  rw [le_div_iff₀ hk', one_mul]
  exact_mod_cast (by omega : k ≤ k + 2 - 1)

private theorem isParisiParameter_par [IsProbabilityMeasure μ] (hk : 0 < k) :
    IsParisiParameter (k + 1) (mPar μ k) (qPar k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨by omega, by simp [mPar], by simp [mPar], fun ℓ hℓ => ?_, by simp [qPar],
    qPar_last hk, fun ℓ hℓ => ?_⟩
  · rcases Nat.eq_zero_or_pos ℓ with rfl | h0
    · simp only [mPar, ite_true, zero_add, one_ne_zero, ite_false]
      split_ifs
      · exact mpar_nonneg _ _
      · exact zero_le_one
    · simp only [mPar, h0.ne', ite_false, Nat.succ_ne_zero, (by omega : ℓ ≤ k), ite_true]
      split_ifs
      · exact mpar_mono _ _
      · exact mpar_le_one _ _
  · unfold qPar
    refine min_le_min_right _ ?_
    gcongr
    omega

/-- A step with variance `0` does nothing. -/
private theorem parisiStep_zero (m : ℝ) (f : ℝ → ℝ) : parisiStep 0 m f = f := by
  funext y
  unfold parisiStep
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]

/-- A step of the recursion in terms of a standard Gaussian variable. -/
private theorem parisiStep_eq_stp {v m : ℝ} (hv : 0 ≤ v) {f : ℝ → ℝ} (hf : Measurable f) :
    parisiStep v m f = stp (Real.sqrt v) m f := by
  have h1 : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (Real.sqrt v * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hv, hv]
  have h2 : ∀ F : ℝ → ℝ, Measurable F →
      ∫ z, F z ∂gaussianReal 0 v.toNNReal = ∫ x, F (Real.sqrt v * x) ∂gaussianReal 0 1 := by
    intro F hF
    rw [h1, integral_map (by fun_prop) hF.aestronglyMeasurable]
  funext y
  unfold parisiStep stp
  rw [h2 (fun z => f (y + z)) (hf.comp (measurable_const_add y)),
    h2 (fun z => Real.exp (m * f (y + z)))
      (Real.measurable_exp.comp ((hf.comp (measurable_const_add y)).const_mul m))]

private theorem deriv_skCovariance (β : ℝ) : deriv (skCovariance β) = fun x => β ^ 2 * x := by
  funext x
  have h1 : HasDerivAt (skCovariance β) (β ^ 2 * (2 * x) / 2) x := by
    have h2 := ((hasDerivAt_pow 2 x).const_mul (β ^ 2)).div_const 2
    refine h2.congr_deriv ?_
    norm_num
  rw [h1.deriv]
  ring

private theorem measurable_lvl (b : ℝ) (m : ℕ → ℝ) (k : ℕ) {f : ℝ → ℝ} (hf : Measurable f) (r : ℕ) :
    Measurable (lvl b m k f r) := by
  induction r with
  | zero => exact hf
  | succ r ih => exact measurable_stp ih _ _

/-- The recursion with the discretised parameters. -/
private theorem parisiRecursion_eq (μ : Measure Arr) (β h : ℝ) (hk : 0 < k) :
    parisiRecursion (deriv (skCovariance β)) (k + 1) (mPar μ k) (qPar k) (k + 2) h =
      lvl (Real.sqrt (β ^ 2 / k)) (mpar μ k) k (fun y => Real.log (Real.cosh y)) k h := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : Measurable fun y : ℝ => Real.log (Real.cosh y) := continuous_log_cosh.measurable
  have h1 : ∀ r ≤ k, parisiRecursion (deriv (skCovariance β)) (k + 1) (mPar μ k) (qPar k) (r + 1) =
      lvl (Real.sqrt (β ^ 2 / k)) (mpar μ k) k (fun y => Real.log (Real.cosh y)) r := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [parisiRecursion, deriv_skCovariance, Nat.sub_zero, qPar_last hk, qPar_of_le hk le_rfl,
        div_self hk'.ne', sub_self, parisiStep_zero]
      rfl
    | succ r ih =>
      intro hr
      rw [parisiRecursion, ih (by omega), deriv_skCovariance]
      have e1 : k + 1 - (r + 1) = k - r := by omega
      obtain ⟨j, hj⟩ : ∃ j, k - r = j + 1 := ⟨k - r - 1, by omega⟩
      rw [e1, lvl, hj, qPar_of_le hk (by omega), qPar_of_le hk (by omega)]
      have e2 : β ^ 2 * (((j + 1 : ℕ) : ℝ) / k) - β ^ 2 * ((j : ℝ) / k) = β ^ 2 / k := by
        push_cast
        ring
      rw [e2, parisiStep_eq_stp (by positivity) (measurable_lvl _ _ _ hm _)]
      simp only [mPar, Nat.succ_ne_zero, ite_false, (by omega : j + 1 ≤ k), ite_true]
  have h2 : parisiRecursion (deriv (skCovariance β)) (k + 1) (mPar μ k) (qPar k) (k + 1 + 1) =
      parisiRecursion (deriv (skCovariance β)) (k + 1) (mPar μ k) (qPar k) (k + 1) := by
    rw [parisiRecursion, deriv_skCovariance, Nat.sub_self]
    have e1 : qPar k (0 + 1) = 0 := by simp [qPar]
    have e2 : qPar k 0 = 0 := by simp [qPar]
    rw [e1, e2, sub_self, parisiStep_zero]
  rw [h2, h1 k le_rfl]

/-- An upper bound for `1 - x ^ 2` by a finite step sum. -/
private theorem one_sub_sq_le_sum (hk : 0 < k) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x ^ 2 ≤ ∑ i ∈ Finset.range k, ind (Set.Iio (((i + 1 : ℕ) : ℝ) / k)) x *
      ((((i + 1 : ℕ) : ℝ) / k) ^ 2 - ((i : ℝ) / k) ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set F : ℕ → ℝ := fun i => max ((i : ℝ) / k) x ^ 2 with hF
  have h2 : ∑ i ∈ Finset.range k, (F (i + 1) - F i) = 1 - x ^ 2 := by
    rw [Finset.sum_range_sub]
    simp only [hF, div_self hk'.ne', Nat.cast_zero, zero_div, max_eq_left h1, max_eq_right h0]
    ring
  rw [← h2]
  refine Finset.sum_le_sum fun i _ => ?_
  have h3 : (0 : ℝ) ≤ (i : ℝ) / k := by positivity
  have h4 : (i : ℝ) / k ≤ ((i + 1 : ℕ) : ℝ) / k := by
    push_cast
    gcongr
    linarith
  by_cases hx : x < ((i + 1 : ℕ) : ℝ) / k
  · rw [ind_of_mem (by exact hx), one_mul]
    simp only [hF]
    rw [max_eq_left hx.le]
    have h5 : ((i : ℝ) / k) ^ 2 ≤ max ((i : ℝ) / k) x ^ 2 :=
      pow_le_pow_left₀ h3 (le_max_left _ _) 2
    linarith
  · rw [ind_of_notMem (by exact hx), zero_mul]
    simp only [hF]
    rw [max_eq_right (not_lt.1 hx), max_eq_right (h4.trans (not_lt.1 hx)), sub_self]

/-- **The functional at the discretised parameters.** -/
private theorem parisiFunctional_le [IsProbabilityMeasure μ] (hμ : GGArray μ) (β h : ℝ)
    (hk : 0 < k) : parisiFunctional (skCovariance β) h (k + 1) (mPar μ k) (qPar k) ≤
      Real.log 2 + lvl (Real.sqrt (β ^ 2 / k)) (mpar μ k) k (fun y => Real.log (Real.cosh y)) k h -
        β ^ 2 / 4 * (1 - ∫ R, (R 0 1 : ℝ) ^ 2 ∂μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsum : ∑ ℓ ∈ Finset.Icc 1 (k + 1), mPar μ k ℓ *
      ((qPar k (ℓ + 1) * deriv (skCovariance β) (qPar k (ℓ + 1)) - skCovariance β (qPar k (ℓ
        + 1))) -
        (qPar k ℓ * deriv (skCovariance β) (qPar k ℓ) - skCovariance β (qPar k ℓ))) =
      β ^ 2 / 2 * ∑ i ∈ Finset.range k, mpar μ k (i + 1) *
        ((((i + 1 : ℕ) : ℝ) / k) ^ 2 - ((i : ℝ) / k) ^ 2) := by
    have e0 : Finset.Icc 1 (k + 1) = Finset.Ico 1 (k + 1 + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e0, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.sum_range_succ, Finset.mul_sum]
    have e1 : qPar k (1 + k + 1) = 1 := by rw [show 1 + k + 1 = k + 2 by omega]; exact qPar_last hk
    have e2 : qPar k (1 + k) = 1 := by
      rw [add_comm, qPar_of_le hk le_rfl, div_self hk'.ne']
    rw [e1, e2, sub_self, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [show 1 + i + 1 = (i + 1) + 1 by omega, add_comm 1 i, qPar_of_le hk (by omega : i + 1 ≤ k),
      qPar_of_le hk hi'.le, deriv_skCovariance]
    simp only [mPar, Nat.succ_ne_zero, ite_false, (by omega : i + 1 ≤ k), ite_true, skCovariance]
    ring
  have hint : ∀ i, Integrable (fun R : Arr => ind (Set.Iio (((i + 1 : ℕ) : ℝ) / k)) (R 0 1 : ℝ) *
      ((((i + 1 : ℕ) : ℝ) / k) ^ 2 - ((i : ℝ) / k) ^ 2)) μ := fun i =>
    (Integrable.of_bound (((measurable_ind measurableSet_Iio).comp
      (measurable_entry 0 1)).aestronglyMeasurable) 1 (ae_of_all _ fun R => by
        rw [Real.norm_eq_abs]
        change |ind _ _| ≤ 1
        rw [abs_of_nonneg (ind_nonneg _ _)]
        exact ind_le_one _ _)).mul_const _
  have hmp : ∀ i, mpar μ k (i + 1) * ((((i + 1 : ℕ) : ℝ) / k) ^ 2 - ((i : ℝ) / k) ^ 2) =
      ∫ R : Arr, ind (Set.Iio (((i + 1 : ℕ) : ℝ) / k)) (R 0 1 : ℝ) *
        ((((i + 1 : ℕ) : ℝ) / k) ^ 2 - ((i : ℝ) / k) ^ 2) ∂μ := fun i => by
    rw [integral_mul_const]
    congr 1
    have hms : MeasurableSet {R : Arr | (R 0 1 : ℝ) ∈ Set.Iio (((i + 1 : ℕ) : ℝ) / k)} :=
      measurable_entry 0 1 measurableSet_Iio
    rw [mpar, ← integral_indicator_one hms]
    refine integral_congr_ae (ae_of_all _ fun R => ?_)
    by_cases hR : (R 0 1 : ℝ) ∈ Set.Iio (((i + 1 : ℕ) : ℝ) / k)
    · change Set.indicator _ _ R = ind _ _
      rw [ind_of_mem hR, Set.indicator_of_mem (by exact hR), Pi.one_apply]
    · change Set.indicator _ _ R = ind _ _
      rw [ind_of_notMem hR, Set.indicator_of_notMem (by exact hR)]
  have hsq : Integrable (fun R : Arr => (R 0 1 : ℝ) ^ 2) μ :=
    Integrable.of_bound (((measurable_entry 0 1).pow_const 2).aestronglyMeasurable) 1
      (ae_of_all _ fun R => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.2 (R 0 1).2))
  have hlow : 1 - ∫ R, (R 0 1 : ℝ) ^ 2 ∂μ ≤ ∑ i ∈ Finset.range k, mpar μ k (i + 1) *
      ((((i + 1 : ℕ) : ℝ) / k) ^ 2 - ((i : ℝ) / k) ^ 2) := by
    simp only [hmp]
    rw [← integral_finsetSum _ fun i _ => hint i]
    have e : 1 - ∫ R, (R 0 1 : ℝ) ^ 2 ∂μ = ∫ R, (1 - (R 0 1 : ℝ) ^ 2) ∂μ := by
      rw [integral_sub (integrable_const _) hsq]
      simp
    rw [e]
    refine integral_mono_ae ((integrable_const _).sub hsq)
      (integrable_finsetSum _ fun i _ => hint i) ?_
    filter_upwards [hμ.nonneg] with R hR
    exact one_sub_sq_le_sum hk (hR 0 1) (R 0 1).2.2
  rw [parisiFunctional]
  dsimp only
  rw [hsum, parisiRecursion_eq μ β h hk]
  have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ β ^ 2 / 4)
  linarith

end Parameters

/-! ### The increments of the log-partition functions -/

section Increment

variable {N P : ℕ}

/-- The coefficients of the cavity field. -/
private noncomputable def bvec (β : ℝ) (σ : Fin N → Bool) (i : Fin N) : ℝ :=
  β * (spin (σ i) / Real.sqrt N)

private theorem dotp_bvec (β : ℝ) (σ τ : Fin N → Bool) :
    dotp (bvec β σ) (bvec β τ) = β ^ 2 * ovl σ τ := by
  rw [dotp, ovl_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [bvec]; ring

/-- Adding one spin to two configurations. -/
private theorem ovl_cons (hN : 0 < N) (x y : Bool) (σ τ : Fin N → Bool) :
    ovl (Fin.cons x σ : Fin (N + 1) → Bool) (Fin.cons y τ : Fin (N + 1) → Bool) =
      (N * ovl σ τ + spin x * spin y) / (N + 1) := by
  have h0 : (N : ℝ) ≠ 0 := by positivity
  have h1 : (N : ℝ) * ovl σ τ = ∑ i, spin (σ i) * spin (τ i) := by
    rw [ovl]
    field_simp
  rw [h1, ovl, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  push_cast
  rw [add_comm]

/-- The system with one more spin, written as a system over pairs. -/
private theorem phi_succ (h : ℝ) (lam : Fin P → ℝ) : phi h (N + 1) lam =
    fe (fun x : Bool × (Fin N → Bool) => cfld h x.2 + h * spin x.1)
      (fun x => pvec lam (Fin.cons x.1 x.2 : Fin (N + 1) → Bool)) := by
  unfold phi fe
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [lse]
  congr 1
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Bool).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  change cfld h (Fin.cons x.1 x.2 : Fin (N + 1) → Bool) + _ = cfld h x.2 + h * spin x.1 + _
  congr 1
  simp only [cfld, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Adding one spin.** -/
private theorem cavity_lower (β h : ℝ) (hN : 0 < N) (lam lam' : Fin P → ℝ) {δ : ℝ}
    (hδ : ∀ r e : ℝ, |r| ≤ 1 → |e| = 1 → |∑ p, lam' p ^ 2 * ((N * r + e) / (N + 1)) ^ (p.1 + 1) -
      (∑ p, lam p ^ 2 * r ^ (p.1 + 1) + β ^ 2 * (r * e))| ≤ δ) :
    Real.log 2 + phi h N lam + cav (cfld h) (pvec (N := N) lam) h (bvec β) ≤
      phi h (N + 1) lam' + 3 * δ := by
  have h1 := fe_cavity (cfld h) (pvec (N := N) lam) h (bvec β)
  have h2 := comparison_linear (fun x : Bool × (Fin N → Bool) => cfld h x.2 + h * spin x.1)
    (fun x => pvec lam' (Fin.cons x.1 x.2 : Fin (N + 1) → Bool))
    (fun x => Sum.elim (pvec lam x.2) (spin x.1 • bvec β x.2)) (δ := δ) fun x y => by
      have e1 : dotp (Sum.elim (pvec lam x.2) (spin x.1 • bvec β x.2))
          (Sum.elim (pvec lam y.2) (spin y.1 • bvec β y.2)) =
          dotp (pvec lam x.2) (pvec lam y.2) +
            dotp (spin x.1 • bvec β x.2) (spin y.1 • bvec β y.2) := by
        rw [dotp_elim]
        rfl
      rw [e1, dotp_smul_smul, dotp_bvec, dotp_pvec, dotp_pvec, ovl_cons hN]
      have h3 := hδ (ovl x.2 y.2) (spin x.1 * spin y.1) (abs_ovl_le _ _)
        (by rw [abs_mul, abs_spin, abs_spin, one_mul])
      simp only [sq] at h3 ⊢
      convert h3 using 4
      ring
  have h3 : ∫ g, (lse fun x : Bool × (Fin N → Bool) => cfld h x.2 + h * spin x.1 +
      dotp (pvec lam' (Fin.cons x.1 x.2 : Fin (N + 1) → Bool)) g) ∂stdG _ = phi h (N + 1) lam' :=
    (phi_succ h lam').symm
  have h4 : ∫ g, (lse fun x : Bool × (Fin N → Bool) => cfld h x.2 + h * spin x.1 +
      dotp (Sum.elim (pvec lam x.2) (spin x.1 • bvec β x.2)) g) ∂stdG _ =
      phi h N lam + Real.log 2 + cav (cfld h) (pvec (N := N) lam) h (bvec β) := h1
  rw [h3, h4] at h2
  have := (abs_le.1 h2).1
  linarith

/-- The second difference of the log-partition function in one coefficient. -/
private noncomputable def sdif (h : ℝ) (N : ℕ) (lam : Fin P → ℝ) (p : Fin P) (t : ℝ) : ℝ :=
  phi h N (lam + t • Pi.single p 1) + phi h N (lam + (-t) • Pi.single p 1) - 2 * phi h N lam

private theorem fe_shift (h : ℝ) (lam : Fin P → ℝ) (p : Fin P) (t : ℝ) :
    (fe (cfld h) fun σ : Fin N → Bool => pvec lam σ + t • pvec (Pi.single p 1) σ) =
      phi h N (lam + t • Pi.single p 1) := by
  unfold phi
  congr 1
  funext σ
  exact (pvec_add_smul lam p t σ).symm

private theorem sdif_nonneg (h : ℝ) (N : ℕ) (lam : Fin P → ℝ) (p : Fin P) (t : ℝ) :
    0 ≤ sdif h N lam p t := by
  have h1 := fe_ge (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) t
  have h2 := fe_ge (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) (-t)
  rw [fe_shift] at h1 h2
  change phi h N lam + _ ≤ _ at h1
  change phi h N lam + _ ≤ _ at h2
  unfold sdif
  linarith

private theorem gdev_pvec_le (hN : 0 < N) (h : ℝ) {lam : Fin P → ℝ} {p : Fin P} {t L : ℝ}
    (ht : 0 < t) (hL : 0 < L) (h0 : ∑ q, lam q ^ 2 ≤ L ^ 2)
    (hp : ∑ q, (lam + t • Pi.single p 1 : Fin P → ℝ) q ^ 2 ≤ L ^ 2)
    (hm : ∑ q, (lam + (-t) • Pi.single p 1 : Fin P → ℝ) q ^ 2 ≤ L ^ 2) :
    gdev (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) ≤
      (Real.log 2 + sdif h N lam p t + 3 * (1 + 2 * L)) / t := by
  have h1 := gdev_le (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) ht hL
    (dotp_pvec_self_le hN h0)
    (fun σ => by rw [← pvec_add_smul]; exact dotp_pvec_self_le hN hp σ)
    (fun σ => by rw [← pvec_add_smul]; exact dotp_pvec_self_le hN hm σ)
  rw [fe_shift, fe_shift] at h1
  exact h1

private theorem abs_mean_ovl_le (h : ℝ) (lam : Fin P → ℝ) (j : ℕ) {M : ℕ} (z o : Fin M) :
    |∑ σ : Fin M → Fin N → Bool, aw (cfld h) (pvec lam) σ * ovl (σ o) (σ z) ^ j| ≤ 1 := by
  rw [← sum_aw (M := M) (cfld h) (pvec (N := N) lam)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [abs_mul, abs_of_nonneg (aw_nonneg _ _ _), abs_pow]
  exact mul_le_of_le_one_right (aw_nonneg _ _ _) (pow_le_one₀ (abs_nonneg _) (abs_ovl_le _ _))

private theorem gmean_nonneg (hN : 0 < N) (h : ℝ) {lam : Fin P → ℝ} {p : Fin P} (hl : 0 < lam p) :
    0 ≤ gmean (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) := by
  rw [gmean_pvec hN h lam p (M := 2) (z := 0) (o := 1) rfl rfl]
  have := (abs_le.1 (abs_mean_ovl_le (N := N) h lam (p.1 + 1) (0 : Fin 2) 1)).2
  exact mul_nonneg hl.le (by linarith)

private theorem gmean_div_le (hN : 0 < N) (h : ℝ) {lam : Fin P → ℝ} {p : Fin P} (hl : 0 < lam p)
    (hp : p.1 = 1) : gmean (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) / lam p ≤ 1 := by
  rw [gmean_pvec hN h lam p (M := 2) (z := 0) (o := 1) rfl rfl, mul_div_cancel_left₀ _ hl.ne', hp]
  have : 0 ≤ ∑ σ : Fin 2 → Fin N → Bool, aw (cfld h) (pvec lam) σ * ovl (σ 1) (σ 0) ^ (1 + 1) :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (aw_nonneg _ _ _) (sq_nonneg _)
  linarith

/-- **Adding a quadratic term.** -/
private theorem phi_update_le (hN : 0 < N) (h : ℝ) {lam : Fin P → ℝ} {p : Fin P} {t B : ℝ}
    (hl : 0 < lam p) (ht : 0 < t) (hB : 0 ≤ B) (hBt : B ≤ 2 * t * lam p) :
    phi h N (Function.update lam p (Real.sqrt (lam p ^ 2 + B))) ≤ phi h N lam +
      B / 2 * (gmean (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) / lam p) +
        B / 2 * (sdif h N lam p t / (t * lam p)) := by
  set l := lam p with hldef
  set τ : ℝ := Real.sqrt (l ^ 2 + B) - l with hτ
  have hs : Real.sqrt (l ^ 2 + B) ^ 2 = l ^ 2 + B := Real.sq_sqrt (by positivity)
  have hτ0 : 0 ≤ τ := by
    rw [hτ, sub_nonneg]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hτB : τ ≤ B / (2 * l) := by
    rw [le_div_iff₀ (by positivity)]
    have h0 : l + τ = Real.sqrt (l ^ 2 + B) := by rw [hτ]; ring
    have h1 : (l + τ) ^ 2 = l ^ 2 + B := by rw [h0, hs]
    nlinarith [sq_nonneg τ]
  have hτt : τ ≤ t := hτB.trans (by
    rw [div_le_iff₀ (by positivity)]
    linarith)
  have h1 := fe_sub_le (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) ht hτ0 hτt
  rw [fe_shift, fe_shift, fe_shift] at h1
  have h2 : lam + τ • Pi.single p 1 = Function.update lam p (Real.sqrt (l ^ 2 + B)) := by
    funext q
    by_cases hq : q = p
    · subst hq
      simp [hτ, ← hldef]
    · simp [hq]
  rw [h2] at h1
  change _ - phi h N lam ≤ τ * (_ + (_ + _ - 2 * phi h N lam) / t) at h1
  set G := gmean (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) with hG
  have hG0 : 0 ≤ G := gmean_nonneg hN h hl
  have hD0 : 0 ≤ sdif h N lam p t := sdif_nonneg h N lam p t
  have h3 : τ * (G + sdif h N lam p t / t) ≤ B / (2 * l) * (G + sdif h N lam p t / t) :=
    mul_le_mul_of_nonneg_right hτB (by positivity)
  have h4 : B / (2 * l) * (G + sdif h N lam p t / t) =
      B / 2 * (G / l) + B / 2 * (sdif h N lam p t / (t * l)) := by
    field_simp
  rw [h4] at h3
  unfold sdif at h3 ⊢
  linarith

end Increment

/-! ### Averages over a grid of coefficients -/

section GridSums

/-- Resampling one coordinate of a uniform grid point. -/
private theorem sum_grid_resample {n J : ℕ} (p : Fin n) (f : (Fin n → Fin J) → ℝ) :
    (J : ℝ) * ∑ x, f x = ∑ x, ∑ j, f (Function.update x p j) := by
  have hinv : Function.Involutive fun y : (Fin n → Fin J) × Fin J =>
      (Function.update y.1 p y.2, y.1 p) := by
    rintro ⟨x, j⟩
    simp
  have h1 : ∑ y : (Fin n → Fin J) × Fin J, f (Function.update y.1 p y.2) =
      ∑ y : (Fin n → Fin J) × Fin J, f y.1 :=
    Equiv.sum_comp hinv.toPerm fun y => f y.1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  rw [h1, Finset.mul_sum]
  simp

private theorem sum_grid_le {n J : ℕ} (p : Fin n) (f : (Fin n → Fin J) → ℝ) {C : ℝ}
    (h : ∀ x, ∑ j, f (Function.update x p j) ≤ C) :
    (J : ℝ) * ∑ x, f x ≤ Fintype.card (Fin n → Fin J) * C := by
  rw [sum_grid_resample p f]
  refine (Finset.sum_le_sum fun x _ => h x).trans ?_
  simp

private theorem sum_second_difference (g : ℕ → ℝ) (J : ℕ) :
    ∑ j ∈ Finset.range J, (g (j + 2) + g j - 2 * g (j + 1)) = g (J + 1) - g J - g 1 + g 0 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih]; ring

/-- A sequence that is often small has often small increments. -/
private theorem frequently_increment {u : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∃ᶠ N : ℕ in atTop, u N < N * a) : ∃ᶠ N : ℕ in atTop, u (N + 1) - u N ≤ b := by
  by_contra hc
  rw [not_frequently] at hc
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hc
  have h1 : ∀ k : ℕ, u N₀ + k * b ≤ u (N₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := not_le.1 (hN₀ (N₀ + k) (by omega))
      rw [← add_assoc]
      push_cast
      linarith
  have h2 : ∀ᶠ N : ℕ in atTop, (N₀ * b - u N₀) / (b - a) ≤ N :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N, hN, hN2, hN3⟩ := (h.and_eventually (h2.and (eventually_ge_atTop N₀))).exists
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN3
  have h3 := h1 k
  rw [div_le_iff₀ (by linarith)] at hN2
  push_cast at hN hN2
  nlinarith

end GridSums

/-! ### The coefficients -/

section Coefficients

variable {P : ℕ}

/-- The coefficients of the unperturbed model. -/
private noncomputable def bas (β : ℝ) (p : Fin (P + 2)) :
  ℝ := if p = 1 then Real.sqrt (β ^ 2 / 2) else 0

/-- The normalised coefficients at a grid point. -/
private noncomputable def kap (β s : ℝ) (J : ℕ) (m : Fin (P + 2) → ℕ) (p : Fin (P + 2)) : ℝ :=
  bas β p + (J + m p) * s

/-- The coefficients at a grid point. -/
private noncomputable def lamN (β s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) (p : Fin (P + 2)) : ℝ :=
  Real.sqrt N * kap β s J m p

/-- The coefficients with an additional quadratic term. -/
private noncomputable def lamP (β s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) : Fin (P + 2) → ℝ :=
  Function.update (lamN β s J N m) 1 (Real.sqrt (lamN β s J N m 1 ^ 2 + β ^ 2 / 2))

variable {β s : ℝ} {J : ℕ} {m : Fin (P + 2) → ℕ}

private theorem bas_nonneg (β : ℝ) (p : Fin (P + 2)) : 0 ≤ bas β p := by
  unfold bas
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

private theorem bas_le (hβ : 0 < β) (p : Fin (P + 2)) : bas β p ≤ β := by
  unfold bas
  split_ifs
  · rw [Real.sqrt_le_left hβ.le]
    nlinarith [sq_nonneg β]
  · exact hβ.le

private theorem lamN_add (β s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) (p : Fin (P + 2)) :
    lamN β s J N m + (Real.sqrt N * s) • Pi.single p 1 =
      lamN β s J N (Function.update m p (m p + 1)) := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp [lamN, kap]
    ring
  · simp [lamN, kap, hq]

private theorem lamN_sub (β s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) (p : Fin (P + 2))
    (hm : 1 ≤ m p) : lamN β s J N m + (-(Real.sqrt N * s)) • Pi.single p 1 =
      lamN β s J N (Function.update m p (m p - 1)) := by
  funext q
  by_cases hq : q = p
  · subst hq
    simp [lamN, kap, Nat.cast_sub hm]
    ring
  · simp [lamN, kap, hq]

private theorem lamN_sq (β s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) (p : Fin (P + 2)) :
    lamN β s J N m p ^ 2 = N * kap β s J m p ^ 2 := by
  rw [lamN, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- The perturbation of the normalised coefficients is small. -/
private theorem kap_bounds (hs : 0 < s) (hJ : 1 ≤ J) (hm : ∀ p, m p ≤ J + 1) (p : Fin (P + 2)) :
    bas β p + J * s ≤ kap β s J m p ∧ kap β s J m p ≤ bas β p + 3 * J * s := by
  have h1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h2 : (m p : ℝ) ≤ J + 1 := by exact_mod_cast hm p
  have h3 : (0 : ℝ) ≤ m p := Nat.cast_nonneg _
  unfold kap
  constructor <;> nlinarith

private theorem kap_pos (hs : 0 < s) (hJ : 1 ≤ J) (hm : ∀ p, m p ≤ J + 1) (p : Fin (P + 2)) :
    0 < kap β s J m p := by
  have h1 : (0 : ℝ) < J := by exact_mod_cast hJ
  have := (kap_bounds (β := β) hs hJ hm p).1
  have h2 := bas_nonneg β p
  have h3 : 0 < J * s := by positivity
  linarith

private theorem kap_sq_bounds (hβ : 0 < β) (hs : 0 < s) (hJ : 1 ≤ J) (hθ : 3 * J * s ≤ 1)
    (hm : ∀ p, m p ≤ J + 1) (p : Fin (P + 2)) :
    |kap β s J m p ^ 2 - bas β p ^ 2| ≤ (2 * β + 1) * (3 * J * s) := by
  obtain ⟨h1, h2⟩ := kap_bounds (β := β) hs hJ hm p
  have h0 := bas_nonneg β p
  have h3 := bas_le hβ p
  have h4 : 0 ≤ (J : ℝ) * s := by positivity
  set y := kap β s J m p - bas β p with hy
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 3 * J * s := by linarith
  have e : kap β s J m p ^ 2 - bas β p ^ 2 = y * (2 * bas β p + y) := by rw [hy]; ring
  rw [e, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul (by linarith) hy1 hy0 (by positivity)

private theorem sum_lamN_sq_le (hβ : 0 < β) (hs : 0 < s) (hJ : 1 ≤ J) (hθ : 3 * J * s ≤ 1)
    (hm : ∀ p, m p ≤ J + 1) (N : ℕ) :
    ∑ p, lamN β s J N m p ^ 2 ≤ (Real.sqrt N * ((P + 2) * (β + 1))) ^ 2 := by
  have h1 : ∀ p, lamN β s J N m p ^ 2 ≤ N * (β + 1) ^ 2 := fun p => by
    rw [lamN_sq]
    have h2 := (kap_bounds (β := β) hs hJ hm p).2
    have h3 := bas_le hβ p
    have h4 := kap_pos (β := β) hs hJ hm p
    gcongr
    linarith
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have h5 : (0 : ℝ) ≤ N * (β + 1) ^ 2 := by positivity
  have h6 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  nlinarith [mul_nonneg h6 h5, mul_nonneg (mul_nonneg h6 h6) h5]

private theorem sum_lamP_sq (β s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) (r : ℝ) :
    ∑ p, lamP β s J N m p ^ 2 * r ^ (p.1 + 1) =
      N * ∑ p, kap β s J m p ^ 2 * r ^ (p.1 + 1) + β ^ 2 / 2 * r ^ 2 := by
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin (P + 2))),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Fin (P + 2)))]
  have h1 : ∑ p ∈ Finset.univ.erase (1 : Fin (P + 2)), lamP β s J N m p ^ 2 * r ^ (p.1 + 1) =
      ∑ p ∈ Finset.univ.erase (1 : Fin (P + 2)), N * (kap β s J m p ^ 2 * r ^ (p.1 + 1)) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [lamP, Function.update_of_ne (Finset.ne_of_mem_erase hp), lamN_sq, mul_assoc]
  rw [h1, lamP, Function.update_self, Real.sq_sqrt (by positivity), lamN_sq]
  simp only [Fin.val_one]
  ring

/-- Evaluation of the unperturbed base sum (only the `p = 1` term contributes). -/
private theorem sum_bas (β : ℝ) (F : ℕ → ℝ) :
    ∑ p : Fin (P + 2), bas β p ^ 2 * F p.1 = β ^ 2 / 2 * F 1 := by
  rw [Finset.sum_eq_single (1 : Fin (P + 2))]
  · rw [bas, ite_eq_left rfl, Real.sq_sqrt (by positivity), Fin.val_one]
  · intro p _ hp
    simp [bas, hp]
  · simp

private theorem abs_sum_kap_le (hβ : 0 < β) (hs : 0 < s) (hJ : 1 ≤ J) (hθ : 3 * J * s ≤ 1)
    (hm : ∀ p, m p ≤ J + 1) {F : ℕ → ℝ} {A : ℝ} (hF : ∀ p : Fin (P + 2), |F p.1| ≤ A) :
    |∑ p, kap β s J m p ^ 2 * F p.1 - β ^ 2 / 2 * F 1| ≤
      (P + 2) * ((2 * β + 1) * (3 * J * s) * A) := by
  rw [← sum_bas (P := P) β F, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ p ∈ (Finset.univ : Finset (Fin (P + 2))),
      |kap β s J m p ^ 2 * F p.1 - bas β p ^ 2 * F p.1| ≤ (2 * β + 1) * (3 * J * s) * A := by
    intro p _
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (kap_sq_bounds hβ hs hJ hθ hm p) (hF p) (abs_nonneg _) (by positivity)
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp

/-- The covariance of the perturbed model is close to that of the model. -/
private theorem cov_model (hβ : 0 < β) (hs : 0 < s) (hJ : 1 ≤ J) (hθ : 3 * J * s ≤ 1)
    (hm : ∀ p, m p ≤ J + 1) (N : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    |β ^ 2 * N / 2 * r ^ 2 - β ^ 2 / 2 - ∑ p, lamP β s J N m p ^ 2 * r ^ (p.1 + 1)| ≤
      β ^ 2 + N * ((P + 2) * ((2 * β + 1) * (3 * J * s))) := by
  have h1 := abs_sum_kap_le (F := fun q => r ^ (q + 1)) (A := 1) hβ hs hJ hθ hm fun p => by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hr
  rw [sum_lamP_sq]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h2 := mul_le_mul_of_nonneg_left h1 hN
  rw [mul_one, ← abs_of_nonneg hN, ← abs_mul, abs_of_nonneg hN] at h2
  have h3 := abs_le.1 h2
  have h4 : r ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hr
  have h5 : 0 ≤ β ^ 2 * r ^ 2 := by positivity
  have h6 : β ^ 2 * r ^ 2 ≤ β ^ 2 := mul_le_of_le_one_right (sq_nonneg β) h4
  simp only [one_add_one_eq_two] at h3
  rw [abs_le]
  constructor <;> nlinarith

/-- The covariance of the model with one more spin. -/
private theorem cov_cavity (hβ : 0 < β) (hs : 0 < s) (hJ : 1 ≤ J) (hθ : 3 * J * s ≤ 1)
    (hm : ∀ p, m p ≤ J + 1) (N : ℕ) {r e : ℝ} (hr : |r| ≤ 1) (he : |e| = 1) :
    |∑ p, lamP β s J (N + 1) m p ^ 2 * ((N * r + e) / (N + 1)) ^ (p.1 + 1) -
      (∑ p, lamN β s J N m p ^ 2 * r ^ (p.1 + 1) + β ^ 2 * (r * e))| ≤
        (P + 2) * ((2 * β + 1) * (3 * J * s) * (2 * P + 5)) + 4 * β ^ 2 / (N + 1) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  set R := (N * r + e) / ((N : ℝ) + 1) with hR
  set w := 1 / ((N : ℝ) + 1) with hw
  have hw0 : 0 < w := by positivity
  have hRr : R = r + w * (e - r) := by
    rw [hR, hw]
    field_simp
    ring
  have hNw : (N : ℝ) * w ≤ 1 := by
    rw [hw, mul_one_div, div_le_one hN1]
    linarith
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one hN1]
    linarith
  have her : |e - r| ≤ 2 := (abs_sub e r).trans (by linarith)
  have hR1 : |R| ≤ 1 := by
    rw [hR, abs_div, abs_of_pos hN1, div_le_one hN1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hN, he]
    nlinarith
  have hd : |R - r| ≤ 2 * w := by
    rw [hRr, add_sub_cancel_left, abs_mul, abs_of_pos hw0]
    nlinarith
  -- powers
  have hpow : ∀ q : ℕ, |R ^ q - r ^ q| ≤ q * (2 * w) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have e1 : R ^ (q + 1) - r ^ (q + 1) = R ^ q * (R - r) + (R ^ q - r ^ q) * r := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_pow]
      have h1 : |R| ^ q * |R - r| ≤ 1 * (2 * w) :=
        mul_le_mul (pow_le_one₀ (abs_nonneg _) hR1) hd (abs_nonneg _) zero_le_one
      have h2 : |R ^ q - r ^ q| * |r| ≤ q * (2 * w) * 1 :=
        mul_le_mul ih hr (abs_nonneg _) (by positivity)
      push_cast
      linarith
  set F : ℕ → ℝ := fun q => (N + 1) * R ^ (q + 1) - N * r ^ (q + 1) with hF
  have hFb : ∀ p : Fin (P + 2), |F p.1| ≤ 2 * P + 5 := by
    intro p
    have e1 : F p.1 = R ^ (p.1 + 1) + N * (R ^ (p.1 + 1) - r ^ (p.1 + 1)) := by
      simp only [hF]; ring
    have h1 : |R ^ (p.1 + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hR1
    have h2 := mul_le_mul_of_nonneg_left (hpow (p.1 + 1)) hN
    have h3 : (N : ℝ) * (((p.1 + 1 : ℕ) : ℝ) * (2 * w)) ≤ 2 * ((p.1 + 1 : ℕ) : ℝ) := by
      have h4 : (0 : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h5 : ((p.1 + 1 : ℕ) : ℝ) ≤ P + 2 := by
      have := p.2
      exact_mod_cast (by omega : p.1 + 1 ≤ P + 2)
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hN]
    linarith
  have h1 := abs_sum_kap_le hβ hs hJ hθ hm hFb
  have e1 : ∑ p, lamP β s J (N + 1) m p ^ 2 * R ^ (p.1 + 1) -
      (∑ p, lamN β s J N m p ^ 2 * r ^ (p.1 + 1) + β ^ 2 * (r * e)) =
      (∑ p, kap β s J m p ^ 2 * F p.1 - β ^ 2 / 2 * F 1) +
        β ^ 2 / 2 * (w * (e - r) ^ 2 + (R ^ 2 - r ^ 2)) := by
    have e2 : ∑ p, kap β s J m p ^ 2 * F p.1 = (N + 1) * ∑ p, kap β s J m p ^ 2 * R ^ (p.1 + 1) -
        ∑ p, lamN β s J N m p ^ 2 * r ^ (p.1 + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lamN_sq]
      simp only [hF]
      ring
    have e3 : F 1 = 2 * r * (e - r) + r ^ 2 + w * (e - r) ^ 2 := by
      have e4 : (N + 1 : ℝ) * w = 1 := by rw [hw]; field_simp
      simp only [hF, hRr]
      linear_combination (2 * r * (e - r) + w * (e - r) ^ 2) * e4
    rw [sum_lamP_sq, e2, e3]
    push_cast
    ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  have h6 : |w * (e - r) ^ 2 + (R ^ 2 - r ^ 2)| ≤ 8 * w := by
    have h7 : (e - r) ^ 2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (e - r)]
    have h8 := hpow 2
    push_cast at h8
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ w * (e - r) ^ 2)]
    nlinarith
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β ^ 2 / 2)]
  calc β ^ 2 / 2 * |w * (e - r) ^ 2 + (R ^ 2 - r ^ 2)| ≤ β ^ 2 / 2 * (8 * w) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = 4 * β ^ 2 / (N + 1) := by rw [hw]; ring

end Coefficients

/-! ### Selection of the coefficients -/

section Selection

variable {β s : ℝ} {J P : ℕ}

/-- Unscaled one-based grid index `(x p : ℕ) + 1` for monomial index `p`. -/
private def gpt (x : Fin (P + 2) → Fin J) (p : Fin (P + 2)) : ℕ := (x p : ℕ) + 1

private theorem gpt_le (x : Fin (P + 2) → Fin J) (p : Fin (P + 2)) : gpt x p ≤ J := (x p).2

private theorem gpt_update (x : Fin (P + 2) → Fin J) (p : Fin (P + 2)) (j : Fin J) :
    gpt (Function.update x p j) = Function.update (gpt x) p (j + 1) := by
  funext q
  by_cases hq : q = p
  · subst hq; simp [gpt]
  · simp [gpt, hq]

/-- The sum of the relative second differences. -/
private noncomputable def err (β h s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) : ℝ :=
  ∑ p, sdif h N (lamN β s J N m) p (Real.sqrt N * s) / (Real.sqrt N * s * lamN β s J N m p)

private theorem step_mul_lamN (β s : ℝ) (J N : ℕ) (m : Fin (P + 2) → ℕ) (p : Fin (P + 2)) :
    Real.sqrt N * s * lamN β s J N m p = N * s * kap β s J m p := by
  have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
  rw [lamN]
  linear_combination (s * kap β s J m p) * this

/-- One step along the grid changes the log-partition function by a bounded amount. -/
private theorem phi_step (h : ℝ) (hs : 0 < s) (hJ : 1 ≤ J) (N : ℕ) (m : Fin (P + 2) → ℕ)
    (p : Fin (P + 2)) {j : ℕ} (hj : j ≤ J) :
    |phi h N (lamN β s J N (Function.update m p (j + 1))) -
      phi h N (lamN β s J N (Function.update m p j))| ≤ 15 * (N * s * (bas β p + J * s)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hb := bas_nonneg β p
  set κ : ℝ := bas β p + (J + j) * s with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h1 := phi_compare h N (lamN β s J N (Function.update m p (j + 1)))
    (lamN β s J N (Function.update m p j)) (δ := N * (s * (2 * κ + s))) fun r hr => by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single p]
      · have e1 : lamN β s J N (Function.update m p (j + 1)) p ^ 2 * r ^ (p.1 + 1) -
            lamN β s J N (Function.update m p j) p ^ 2 * r ^ (p.1 + 1) =
              N * (s * (2 * κ + s)) * r ^ (p.1 + 1) := by
          rw [lamN_sq, lamN_sq]
          simp only [kap, Function.update_self, hκ]
          push_cast
          ring
        rw [e1, abs_mul, abs_of_nonneg (by positivity), abs_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hr)
      · intro q _ hq
        simp [lamN, kap, hq]
      · simp
  refine h1.trans ?_
  have h2 : 2 * κ + s ≤ 5 * (bas β p + J * s) := by rw [hκ]; nlinarith
  have h3 : N * (s * (2 * κ + s)) ≤ N * (s * (5 * (bas β p + J * s))) := by gcongr
  linarith

/-- The average over the grid of the relative second differences is small. -/
private theorem grid_err (h : ℝ) (hs : 0 < s) (hJ : 1 ≤ J) {N : ℕ} (hN : 0 < N) :
    (J : ℝ) * ∑ x : Fin (P + 2) → Fin J, err β h s J N (gpt x) ≤
      Fintype.card (Fin (P + 2) → Fin J) * (30 * (P + 2)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold err
  rw [Finset.sum_comm, Finset.mul_sum]
  have key : ∀ p ∈ (Finset.univ : Finset (Fin (P + 2))),
      (J : ℝ) * ∑ x : Fin (P + 2) → Fin J, sdif h N (lamN β s J N (gpt x)) p (Real.sqrt N * s) /
        (Real.sqrt N * s * lamN β s J N (gpt x) p) ≤ Fintype.card (Fin (P + 2) → Fin J) * 30 := by
    intro p _
    refine sum_grid_le p (fun x => sdif h N (lamN β s J N (gpt x)) p (Real.sqrt N * s) /
        (Real.sqrt N * s * lamN β s J N (gpt x) p)) fun x => ?_
    have hb := bas_nonneg β p
    set D : ℝ := N * s * (bas β p + J * s) with hD
    have hD0 : 0 < D := by positivity
    set g : ℕ → ℝ := fun j => phi h N (lamN β s J N (Function.update (gpt x) p j)) with hg
    have h1 : ∀ j : Fin J, sdif h N (lamN β s J N (gpt (Function.update x p j))) p
        (Real.sqrt N * s) / (Real.sqrt N * s * lamN β s J N (gpt (Function.update x p j)) p) ≤
          (g (j + 2) + g j - 2 * g (j + 1)) / D := by
      intro j
      have e1 : sdif h N (lamN β s J N (gpt (Function.update x p j))) p (Real.sqrt N * s) =
          g (j + 2) + g j - 2 * g (j + 1) := by
        rw [sdif, lamN_add, lamN_sub β s J N _ p (by rw [gpt_update]; simp), gpt_update]
        simp only [Function.update_self, Function.update_idem, hg, Nat.add_sub_cancel]
      rw [← e1, step_mul_lamN]
      refine div_le_div_of_nonneg_left (sdif_nonneg _ _ _ _ _) hD0 ?_
      rw [hD]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (kap_bounds hs hJ (fun q => (gpt_le _ q).trans (Nat.le_succ J)) p).1
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← Finset.sum_div, div_le_iff₀ hD0,
      ← Finset.sum_range fun j => g (j + 2) + g j - 2 * g (j + 1), sum_second_difference]
    have h2 := (abs_le.1 (phi_step (β := β) h hs hJ N (gpt x) p le_rfl)).2
    have h3 := (abs_le.1 (phi_step (β := β) h hs hJ N (gpt x) p (Nat.zero_le J))).1
    simp only [hg]
    rw [zero_add] at h3
    linarith
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Cavity expression used in `select` to lower-bound the increment of `phi` along the
size-dependent coefficient grid, up to small errors. -/
private noncomputable def incr (β h : ℝ) (N : ℕ) (lam : Fin (P + 2) → ℝ) : ℝ :=
  Real.log 2 + cav (cfld h) (pvec (N := N) lam) h (bvec β) -
    β ^ 2 / 4 * (gmean (cfld h) (pvec (N := N) lam) (pvec (Pi.single 1 1)) / lam 1)

/-- A grid point with a small increment and small second differences. -/
private theorem select (hβ : 0 < β) (h : ℝ) (hs : 0 < s) (hJ : 1 ≤ J) (hθ : 3 * J * s ≤ 1) {N : ℕ}
    (hN : 0 < N) {K A : ℝ} (hK : 0 ≤ K) (hNs : β ^ 2 ≤ N * s ^ 2)
    (hA : ∑ x : Fin (P + 2) → Fin J, (phi h (N + 1) (lamP β s J (N + 1) (gpt x)) -
      phi h N (lamP β s J N (gpt x))) ≤ Fintype.card (Fin (P + 2) → Fin J) * A) :
    ∃ x : Fin (P + 2) → Fin J, incr β h N (lamN β s J N (gpt x)) ≤
      A + (β ^ 2 / 4 + K) * (30 * (P + 2) / J) +
        3 * ((P + 2) * ((2 * β + 1) * (3 * J * s) * (2 * P + 5)) + 4 * β ^ 2 / (N + 1)) -
          K * err β h s J N (gpt x) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have instLocalAuto2 : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  have hK2 : 0 ≤ β ^ 2 / 4 + K := by positivity
  have h1 : ∑ x : Fin (P + 2) → Fin J, err β h s J N (gpt x) ≤
      Fintype.card (Fin (P + 2) → Fin J) * (30 * (P + 2) / J) := by
    rw [mul_div_assoc', le_div_iff₀ hJ', mul_comm]
    exact grid_err h hs hJ hN
  have h2 : ∑ x : Fin (P + 2) → Fin J, ((phi h (N + 1) (lamP β s J (N + 1) (gpt x)) -
      phi h N (lamP β s J N (gpt x))) + (β ^ 2 / 4 + K) * err β h s J N (gpt x)) ≤
        ∑ _x : Fin (P + 2) → Fin J, (A + (β ^ 2 / 4 + K) * (30 * (P + 2) / J)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_add]
    have := mul_le_mul_of_nonneg_left h1 hK2
    linarith
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h2
  refine ⟨x, ?_⟩
  have hm : ∀ p, gpt x p ≤ J + 1 := fun p => (gpt_le x p).trans (Nat.le_succ J)
  have hl : ∀ p, 0 < lamN β s J N (gpt x) p := fun p =>
    mul_pos (Real.sqrt_pos.2 hN') (kap_pos hs hJ hm p)
  have ht : 0 < Real.sqrt N * s := mul_pos (Real.sqrt_pos.2 hN') hs
  have h3 := cavity_lower β h hN (lamN β s J N (gpt x)) (lamP β s J (N + 1) (gpt x))
    fun r e hr he => cov_cavity hβ hs hJ hθ hm N hr he
  have hB : β ^ 2 / 2 ≤ 2 * (Real.sqrt N * s) * lamN β s J N (gpt x) 1 := by
    rw [mul_assoc, step_mul_lamN]
    have h4 := (kap_bounds (β := β) hs hJ hm 1).1
    have h5 := bas_nonneg β (1 : Fin (P + 2))
    have h6 : s ≤ J * s := le_mul_of_one_le_left hs.le (by exact_mod_cast hJ)
    have h7 : N * s * s ≤ N * s * kap β s J (gpt x) 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [sq_nonneg β]
  have h4 := phi_update_le hN h (hl 1) ht (by positivity : 0 ≤ β ^ 2 / 2) hB
  change phi h N (lamP β s J N (gpt x)) ≤ _ at h4
  have h5 : sdif h N (lamN β s J N (gpt x)) 1 (Real.sqrt N * s) /
      (Real.sqrt N * s * lamN β s J N (gpt x) 1) ≤ err β h s J N (gpt x) :=
    Finset.single_le_sum (f := fun p => sdif h N (lamN β s J N (gpt x)) p (Real.sqrt N * s) /
      (Real.sqrt N * s * lamN β s J N (gpt x) p))
      (fun p _ => div_nonneg (sdif_nonneg _ _ _ _ _) (mul_pos ht (hl p)).le) (Finset.mem_univ 1)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ β ^ 2 / 4)
  have e1 : β ^ 2 / 2 / 2 = β ^ 2 / 4 := by ring
  rw [e1] at h4
  unfold incr
  linarith

private theorem gpt_le_succ (x : Fin (P + 2) → Fin J) (p : Fin (P + 2)) : gpt x p ≤ J + 1 :=
  (gpt_le x p).trans (Nat.le_succ J)

private theorem lamN_pos (hs : 0 < s) (hJ : 1 ≤ J) {N : ℕ} (hN : 0 < N)
    (x : Fin (P + 2) → Fin J) (p : Fin (P + 2)) : 0 < lamN β s J N (gpt x) p :=
  mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hN)) (kap_pos hs hJ (gpt_le_succ x) p)

private theorem sdif_div_le_err (h : ℝ) (hs : 0 < s) (hJ : 1 ≤ J) {N : ℕ} (hN : 0 < N)
    (x : Fin (P + 2) → Fin J) (p : Fin (P + 2)) :
    sdif h N (lamN β s J N (gpt x)) p (Real.sqrt N * s) /
      (Real.sqrt N * s * lamN β s J N (gpt x) p) ≤ err β h s J N (gpt x) := by
  have ht : 0 < Real.sqrt N * s := mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hN)) hs
  exact Finset.single_le_sum (f := fun p => sdif h N (lamN β s J N (gpt x)) p (Real.sqrt N * s) /
      (Real.sqrt N * s * lamN β s J N (gpt x) p))
      (fun p _ => div_nonneg (sdif_nonneg _ _ _ _ _) (mul_pos ht (lamN_pos hs hJ hN x p)).le)
      (Finset.mem_univ p)

/-- If the free energy is often small, then so are the averages over the grid. -/
private theorem avg_often_small (hβ : 0 < β) (h : ℝ) (hs : 0 < s) (hJ : 1 ≤ J)
    (hθ : 3 * J * s ≤ 1) {P₀ ε : ℝ} (hε : 0 < ε)
    (hC : ((P : ℝ) + 2) * ((2 * β + 1) * (3 * J * s)) ≤ ε / 96)
    (hf : ∃ᶠ N : ℕ in atTop, freeEnergy β h N < P₀ - ε) :
    ∃ᶠ N : ℕ in atTop, ∑ x : Fin (P + 2) → Fin J, phi h N (lamP β s J N (gpt x)) <
      N * (((Fintype.card (Fin (P + 2) → Fin J) : ℕ) : ℝ) * (P₀ - ε / 2)) := by
  have e1 : ∀ᶠ N : ℕ in atTop, 12 * β ^ 2 / ε ≤ N :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine (hf.and_eventually (e1.and (eventually_gt_atTop 0))).mono fun N ⟨h2, h3, h4⟩ => ?_
  have hN' : (0 : ℝ) < N := by exact_mod_cast h4
  rw [div_le_iff₀ hε] at h3
  have h5 : ∀ x : Fin (P + 2) → Fin J, phi h N (lamP β s J N (gpt x)) < N * (P₀ - ε / 2) := by
    intro x
    have h6 := (abs_le.1 (sk_compare β h h4 (lamP β s J N (gpt x))
      fun r hr => cov_model hβ hs hJ hθ (gpt_le_succ x) N hr)).1
    have h10 := mul_le_mul_of_nonneg_left hC hN'.le
    have h11 := mul_lt_mul_of_pos_left h2 hN'
    have h12 := mul_pos hN' hε
    linarith
  have instLocalAuto3 : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => h5 x).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Small second differences imply small fluctuations. -/
private theorem fluct_le (hβ : 0 < β) (h : ℝ) (hs : 0 < s) (hJ : 1 ≤ J) (hθ : 3 * J * s ≤ 1)
    {N : ℕ} (hN : 0 < N) (x : Fin (P + 2) → Fin J) (p : Fin (P + 2)) {η : ℝ} (hη : 0 < η)
    (hNη : (2 * (4 + 6 * (((P : ℝ) + 2) * (β + 1))) / (η * s ^ 2)) ^ 2 ≤ N)
    (he : err β h s J N (gpt x) ≤ η / 2) :
    gdev (cfld h) (pvec (N := N) (lamN β s J N (gpt x))) (pvec (Pi.single p 1)) ≤
      η * lamN β s J N (gpt x) p := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN'
  have ht : 0 < Real.sqrt N * s := mul_pos hsN hs
  have hl := lamN_pos (β := β) hs hJ hN x p
  have hm := gpt_le_succ x
  set b : ℝ := ((P : ℝ) + 2) * (β + 1) with hb
  have hb0 : 0 < b := by positivity
  have h3 := gdev_pvec_le hN h (lam := lamN β s J N (gpt x)) (p := p) ht (mul_pos hsN hb0)
    (sum_lamN_sq_le hβ hs hJ hθ hm N)
    (by
      rw [lamN_add]
      refine sum_lamN_sq_le hβ hs hJ hθ (fun q => ?_) N
      by_cases hq : q = p
      · subst hq; simpa using gpt_le x q
      · simpa [hq] using hm q)
    (by
      rw [lamN_sub β s J N _ p (by simp [gpt])]
      refine sum_lamN_sq_le hβ hs hJ hθ (fun q => ?_) N
      by_cases hq : q = p
      · subst hq; simpa using (Nat.sub_le _ _).trans (hm q)
      · simpa [hq] using hm q)
  refine h3.trans ?_
  rw [div_le_iff₀ ht]
  have h4 := (div_le_iff₀ (mul_pos ht hl)).1 ((sdif_div_le_err h hs hJ hN x p).trans he)
  have h6 : N * s ^ 2 ≤ Real.sqrt N * s * lamN β s J N (gpt x) p := by
    rw [step_mul_lamN]
    have h7 := (kap_bounds (β := β) hs hJ hm p).1
    have h8 := bas_nonneg β p
    have h9 : s ≤ J * s := le_mul_of_one_le_left hs.le hJ'
    have h10 : N * s * s ≤ N * s * kap β s J (gpt x) p :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h5 : 4 + 6 * (Real.sqrt N * b) ≤
      η / 2 * (Real.sqrt N * s * lamN β s J N (gpt x) p) := by
    have h7 : 2 * (4 + 6 * b) / (η * s ^ 2) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hNη
    rw [div_le_iff₀ (by positivity)] at h7
    have h8 : 1 ≤ Real.sqrt N := by
      rw [Real.one_le_sqrt]
      exact_mod_cast hN
    have h9 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN'.le
    have h10 := mul_le_mul_of_nonneg_left h7 hsN.le
    have h11 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ η / 2)
    have h12 : Real.sqrt N * (Real.sqrt N * (η * s ^ 2)) = N * (η * s ^ 2) := by
      rw [← mul_assoc, h9]
    rw [h12] at h10
    linarith
  have h7 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  linarith

private theorem neg_le_incr (h : ℝ) {N : ℕ} (hN : 0 < N) {lam : Fin (P + 2) → ℝ}
    (hl : 0 < lam 1) : -(β ^ 2 / 4) ≤ incr β h N lam := by
  have h3 := gmean_div_le hN h hl (Fin.val_one P)
  have h4 := cav_nonneg (cfld h) (pvec (N := N) lam) h (bvec β)
  have h5 := Real.log_nonneg one_le_two
  have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ β ^ 2 / 4)
  unfold incr
  linarith

/-- The choice of the size of the grid and of the step. -/
private theorem exists_grid {β ε n K C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ (J : ℕ) (s : ℝ), 1 ≤ J ∧ 0 < s ∧ 3 * J * s ≤ 1 ∧
      (β ^ 2 / 4 + K) * (30 * n / J) ≤ ε / 16 ∧ C * (3 * J * s) ≤ ε / 96 := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 1 ((β ^ 2 / 4 + K) * (480 * n) / ε))
  have hJ1 : (1 : ℝ) ≤ J := (le_max_left _ _).trans hJ
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ2 := (le_max_right _ _).trans hJ
  rw [div_le_iff₀ hε] at hJ2
  have hθ0 : 0 < min 1 (ε / (96 * C)) := lt_min one_pos (by positivity)
  have hsθ : 3 * J * (min 1 (ε / (96 * C)) / (3 * J)) = min 1 (ε / (96 * C)) := by field_simp
  refine ⟨J, min 1 (ε / (96 * C)) / (3 * J), by exact_mod_cast hJ1, by positivity, ?_, ?_, ?_⟩
  · rw [hsθ]
    exact min_le_left _ _
  · rw [mul_div_assoc', div_le_iff₀ hJ0]
    linarith
  · rw [hsθ]
    have h1 : min 1 (ε / (96 * C)) ≤ ε / (96 * C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith

/-- Existence of a system size and grid coefficients with small fluctuations and cavity
expression `incr` at most `P₀ - ε / 8`. -/
private theorem exists_system (hβ : 0 < β) (h : ℝ) {P₀ ε : ℝ} (hε : 0 < ε)
    (hf : ∃ᶠ N : ℕ in atTop, freeEnergy β h N < P₀ - ε) (P : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ N, 0 < N ∧ ∃ lam : Fin (P + 2) → ℝ, (∀ p, 0 < lam p) ∧
      (∀ p, gdev (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) ≤ η * lam p) ∧
        incr β h N lam ≤ P₀ - ε / 8 := by
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ K * (η / 2) = |P₀| + β ^ 2 / 4 + 1 :=
    ⟨2 * (|P₀| + β ^ 2 / 4 + 1) / η, by positivity, by field_simp⟩
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  obtain ⟨J, s, hJ, hs, hθ, hJ2, hC⟩ := exists_grid (β := β) (ε := ε) (n := (P : ℝ) + 2) (K := K)
    (C := ((P : ℝ) + 2) * ((2 * β + 1) * (2 * P + 5))) hε (by positivity)
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hC1 : ((P : ℝ) + 2) * ((2 * β + 1) * (3 * J * s)) ≤ ε / 96 := by
    refine le_trans ?_ hC
    have h8 : 0 ≤ ((P : ℝ) + 2) * ((2 * β + 1) * (3 * J * s)) := by positivity
    have h9 : ((P : ℝ) + 2) * ((2 * β + 1) * (2 * P + 5)) * (3 * J * s) =
        ((P : ℝ) + 2) * ((2 * β + 1) * (3 * J * s)) * (2 * P + 5) := by ring
    rw [h9]
    exact le_mul_of_one_le_right h8 (by linarith)
  have hcard : (0 : ℝ) < ((Fintype.card (Fin (P + 2) → Fin J) : ℕ) : ℝ) := by
    have instLocalAuto4 : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
    exact Nat.cast_pos.2 Fintype.card_pos
  have h2 := frequently_increment
    (u := fun N => ∑ x : Fin (P + 2) → Fin J, phi h N (lamP β s J N (gpt x)))
    (b := ((Fintype.card (Fin (P + 2) → Fin J) : ℕ) : ℝ) * (P₀ - ε / 4))
    (mul_lt_mul_of_pos_left (by linarith) hcard) (avg_often_small hβ h hs hJ hθ hε hC1 hf)
  have e1 : ∀ᶠ N : ℕ in atTop, 384 * β ^ 2 / ε ≤ N :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e2 : ∀ᶠ N : ℕ in atTop, β ^ 2 / s ^ 2 ≤ N :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e3 : ∀ᶠ N : ℕ in atTop,
      (2 * (4 + 6 * (((P : ℝ) + 2) * (β + 1))) / (η * s ^ 2)) ^ 2 ≤ N :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨N, hN1, hN2, hN3, hN4, hN5⟩ :=
    (h2.and_eventually (e1.and (e2.and (e3.and (eventually_gt_atTop 0))))).exists
  rw [div_le_iff₀ (by positivity)] at hN2 hN3
  rw [← Finset.sum_sub_distrib] at hN1
  obtain ⟨x, hx⟩ := select hβ h hs hJ hθ hN5 hK0.le hN3 hN1
  have hl := lamN_pos (β := β) hs hJ hN5 x
  have hx2 : incr β h N (lamN β s J N (gpt x)) ≤ P₀ - ε / 8 - K * err β h s J N (gpt x) := by
    have h3 : 4 * β ^ 2 / ((N : ℝ) + 1) ≤ ε / 96 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h4 : ((P : ℝ) + 2) * ((2 * β + 1) * (3 * J * s) * (2 * P + 5)) =
        ((P : ℝ) + 2) * ((2 * β + 1) * (2 * P + 5)) * (3 * J * s) := by ring
    rw [h4] at hx
    linarith
  have her0 : 0 ≤ err β h s J N (gpt x) := by
    refine (div_nonneg (sdif_nonneg _ _ _ _ _) (mul_pos ?_ (hl 0)).le).trans
      (sdif_div_le_err h hs hJ hN5 x 0)
    exact mul_pos (Real.sqrt_pos.2 (by exact_mod_cast hN5)) hs
  have her1 : err β h s J N (gpt x) ≤ η / 2 := by
    refine le_of_mul_le_mul_left ?_ hK0
    rw [hK]
    linarith [le_abs_self P₀, neg_le_incr (β := β) h hN5 (hl 1)]
  refine ⟨N, hN5, lamN β s J N (gpt x), hl,
    fun p => fluct_le hβ h hs hJ hθ hN5 x p hη hN4 her1, hx2.trans ?_⟩
  linarith [mul_nonneg hK0.le her0]

end Selection

/-! ### The laws of the overlap arrays -/

section Laws

variable {N P M : ℕ} {ι : Type*} [Fintype ι]

/-- The index `i`, cut off at `M`. -/
private def clip (M i : ℕ) : Fin (M + 1) := ⟨min i M, by omega⟩

private theorem clip_of_le {i : ℕ} (hi : i ≤ M) : clip M i = ⟨i, by omega⟩ :=
  Fin.ext (min_eq_left hi)

/-- The overlap array of finitely many replicas, extended by the last replica. -/
private noncomputable def arr (σ : Fin (M + 1) → Fin N → Bool) : Arr := fun i j =>
  ⟨ovl (σ (clip M i)) (σ (clip M j)), abs_le.1 (abs_ovl_le _ _)⟩

private theorem arr_apply (σ : Fin (M + 1) → Fin N → Bool) (i j : ℕ) :
    (arr σ i j : ℝ) = ovl (σ (clip M i)) (σ (clip M j)) := rfl

/-- The law of the overlap array of `M + 1` replicas. -/
private noncomputable def olaw (M : ℕ) (c : (Fin N → Bool) → ℝ) (a : (Fin N → Bool) → ι → ℝ) :
    Measure Arr :=
  ∑ σ : Fin (M + 1) → Fin N → Bool, ENNReal.ofReal (aw c a σ) • Measure.dirac (arr σ)

private theorem olaw_apply (c : (Fin N → Bool) → ℝ) (a : (Fin N → Bool) → ι → ℝ) (E : Set Arr) :
    olaw M c a E = ∑ σ : Fin (M + 1) → Fin N → Bool,
      ENNReal.ofReal (aw c a σ) * E.indicator 1 (arr σ) := by
  simp [olaw]

private instance instIsProbabilityMeasureOlaw (c : (Fin N → Bool) → ℝ)
    (a : (Fin N → Bool) → ι → ℝ) : IsProbabilityMeasure (olaw M c a) := by
  constructor
  rw [olaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ => aw_nonneg c a σ, sum_aw, ENNReal.ofReal_one]

private theorem ae_olaw (c : (Fin N → Bool) → ℝ) (a : (Fin N → Bool) → ι → ℝ) {p : Arr → Prop}
    (hp : ∀ σ : Fin (M + 1) → Fin N → Bool, p (arr σ)) : ∀ᵐ R ∂olaw M c a, p R := by
  rw [ae_iff, olaw_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Set.indicator_of_notMem (by simpa using hp σ), mul_zero]

private theorem integral_olaw (c : (Fin N → Bool) → ℝ) (a : (Fin N → Bool) → ι → ℝ) (g : Arr → ℝ) :
    ∫ R, g R ∂olaw M c a = ∑ σ : Fin (M + 1) → Fin N → Bool, aw c a σ * g (arr σ) := by
  rw [olaw, integral_finsetSum_measure fun σ _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (aw_nonneg c a σ), smul_eq_mul]

/-- Overlap matrices are positive semidefinite. -/
private theorem ovl_psd (τ : ℕ → Fin N → Bool) (n : ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, c a * c b * ovl (τ a) (τ b) := by
  have h1 : ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, c a * c b * ovl (τ a) (τ b) =
      ∑ i, (∑ a ∈ Finset.range n, c a * (spin (τ a i) / Real.sqrt N)) ^ 2 := by
    have h2 : ∀ i : Fin N, (∑ a ∈ Finset.range n, c a * (spin (τ a i) / Real.sqrt N)) ^ 2 =
        ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, c a * (spin (τ a i) / Real.sqrt N) *
          (c b * (spin (τ b i) / Real.sqrt N)) := fun i => by rw [sq, Finset.sum_mul_sum]
    simp only [h2]
    refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_)))
    rw [ovl_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private theorem sum_aw_perm (c : (Fin N → Bool) → ℝ) (a : (Fin N → Bool) → ι → ℝ)
    (e : Equiv.Perm (Fin M)) (g : (Fin M → Fin N → Bool) → ℝ) :
    ∑ σ, aw c a σ * g (σ ∘ e) = ∑ σ, aw c a σ * g σ := by
  rw [← integral_sum_wt c a fun σ => g (σ ∘ e), ← integral_sum_wt]
  exact integral_congr_ae (ae_of_all _ fun x => sum_wt_perm _ e g)

/-- Exchangeability of the first replicas. -/
private theorem olaw_exch (c : (Fin N → Bool) → ℝ) (a : (Fin N → Bool) → ι → ℝ) {ρ : ℕ → ℕ}
    (hρ : Function.Injective ρ) {n : ℕ} (hn : n ≤ M) (hρM : ∀ k < n, ρ k ≤ M) {f : Arr → ℝ}
    (hf : DepOn n f) :
    ∫ R, f (Arr.perm ρ R) ∂olaw M c a = ∫ R, f R ∂olaw M c a := by
  set j : Fin n → Fin (M + 1) := fun k => ⟨k, by omega⟩ with hj
  set r : Fin n → Fin (M + 1) := fun k => ⟨ρ k, Nat.lt_succ_of_le (hρM k k.2)⟩ with hr
  have hji : Function.Injective j := fun k l h => Fin.ext (Fin.mk.inj_iff.1 h)
  have hri : Function.Injective r := fun k l h => Fin.ext (hρ (Fin.mk.inj_iff.1 h))
  set e₀ : {x // x ∈ Set.range j} ≃ {x // x ∈ Set.range r} :=
    (Equiv.ofInjective j hji).symm.trans (Equiv.ofInjective r hri) with he₀
  classical
  set e : Equiv.Perm (Fin (M + 1)) := e₀.extendSubtype with he
  have hej : ∀ k, e (j k) = r k := fun k => by
    rw [he, Equiv.extendSubtype_apply_of_mem e₀ (j k) ⟨k, rfl⟩, he₀, Equiv.trans_apply]
    have h1 : (Equiv.ofInjective j hji).symm ⟨j k, ⟨k, rfl⟩⟩ = k :=
      (Equiv.symm_apply_eq _).2 rfl
    rw [h1]
    rfl
  rw [integral_olaw, integral_olaw, ← sum_aw_perm c a e fun σ => f (arr σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine hf _ _ fun x hx y hy => Subtype.ext ?_
  have h1 : ∀ k (hk : k < n), e (clip M k) = clip M (ρ k) := fun k hk => by
    rw [clip_of_le (hk.le.trans hn), clip_of_le (hρM k hk)]
    exact hej ⟨k, hk⟩
  change ovl (σ (clip M (ρ x))) (σ (clip M (ρ y))) = ovl (σ (e (clip M x))) (σ (e (clip M y)))
  rw [h1 x hx, h1 y hy]

/-- The approximate Ghirlanda–Guerra identities. -/
private theorem olaw_gg (hN : 0 < N) (h : ℝ) {lam : Fin P → ℝ} {q : Fin P} (hl : 0 < lam q) {η : ℝ}
    (hg : gdev (cfld h) (pvec (N := N) lam) (pvec (Pi.single q 1)) ≤ η * lam q) {n p : ℕ}
    (hp : p < n) (hn : n ≤ M) {f : Arr → ℝ} (hf1 : ∀ R, |f R| ≤ 1) (hf : DepOn n f) :
    |(n : ℝ) * ∫ R, f R * (R p n : ℝ) ^ (q.1 + 1) ∂olaw M (cfld h) (pvec (N := N) lam) -
      ((∫ R, f R ∂olaw M (cfld h) (pvec (N := N) lam)) *
        ∫ R, (R 0 1 : ℝ) ^ (q.1 + 1) ∂olaw M (cfld h) (pvec (N := N) lam) +
          ∑ l ∈ (Finset.range n).erase p,
            ∫ R, f R * (R p l : ℝ) ^ (q.1 + 1) ∂olaw M (cfld h) (pvec (N := N) lam))| ≤ η := by
  have hz : (clip M 0).1 = 0 := Nat.zero_min M
  have ho : (clip M 1).1 = 1 := min_eq_left (by omega)
  have hcp : (clip M p).1 = p := min_eq_left (by omega)
  have hcn : (clip M n).1 = n := min_eq_left hn
  have h1 := gg_finite (M := M + 1) (cfld h) (pvec (N := N) lam) (pvec (Pi.single q 1))
    (C := fun σ τ : Fin N → Bool => ovl σ τ ^ (q.1 + 1)) (dotp_pvec_single lam q)
    (fun σ => by rw [ovl_self hN, one_pow]) (n := n) (p := clip M p) (q := clip M n)
    (z := clip M 0) (o := clip M 1) (by omega) hcn hz ho (f := fun σ => f (arr σ))
    (fun σ τ i hi => hf _ _ fun x hx y hy => Subtype.ext (by
      have h2 : ∀ k < n, clip M k ≠ i := fun k hk h3 => by
        have h4 : (clip M k).1 = k := min_eq_left (by omega)
        rw [h3] at h4
        omega
      rw [arr_apply, arr_apply, Function.update_of_ne (h2 x hx), Function.update_of_ne (h2 y hy)]))
    fun σ => hf1 _
  have h2 := h1.trans hg
  rw [abs_mul, abs_of_pos hl, mul_comm η] at h2
  have h3 := le_of_mul_le_mul_left h2 hl
  refine le_trans (le_of_eq ?_) h3
  rw [← abs_neg]
  congr 1
  simp only [integral_olaw, arr_apply]
  have h4 : ∑ l ∈ (Finset.univ.filter fun l : Fin (M + 1) => l.1 < n).erase (clip M p),
      ∑ σ : Fin (M + 1) → Fin N → Bool, aw (cfld h) (pvec lam) σ *
        (f (arr σ) * ovl (σ l) (σ (clip M p)) ^ (q.1 + 1)) =
      ∑ l ∈ (Finset.range n).erase p, ∑ σ : Fin (M + 1) → Fin N → Bool,
        aw (cfld h) (pvec lam) σ * (f (arr σ) * ovl (σ (clip M p)) (σ (clip M l)) ^ (q.1 + 1)) := by
    refine Finset.sum_nbij' (fun l => l.1) (fun l => clip M l) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        at hl ⊢
      exact ⟨fun h5 => hl.1 (Fin.ext (h5.trans hcp.symm)), hl.2⟩
    · intro l hl
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        at hl ⊢
      have h5 : (clip M l).1 = l := min_eq_left (by omega)
      exact ⟨fun h6 => hl.1 (by rw [← h5, h6, hcp]), by omega⟩
    · intro l hl
      exact Fin.ext (min_eq_left (Nat.lt_succ_iff.1 l.2))
    · intro l hl
      simp only [Finset.mem_erase, Finset.mem_range] at hl
      exact min_eq_left (by omega)
    · intro l hl
      have h5 : clip M l.1 = l := Fin.ext (min_eq_left (Nat.lt_succ_iff.1 l.2))
      simp only [h5]
      exact Finset.sum_congr rfl fun σ _ => by rw [ovl_comm]
  rw [h4]
  have h5 : ∑ σ : Fin (M + 1) → Fin N → Bool, aw (cfld h) (pvec lam) σ *
      ovl (σ (clip M 1)) (σ (clip M 0)) ^ (q.1 + 1) =
      ∑ σ : Fin (M + 1) → Fin N → Bool, aw (cfld h) (pvec lam) σ *
        ovl (σ (clip M 0)) (σ (clip M 1)) ^ (q.1 + 1) :=
    Finset.sum_congr rfl fun σ _ => by rw [ovl_comm]
  have h6 : ∑ σ : Fin (M + 1) → Fin N → Bool, aw (cfld h) (pvec lam) σ *
      (f (arr σ) * ovl (σ (clip M n)) (σ (clip M p)) ^ (q.1 + 1)) =
      ∑ σ : Fin (M + 1) → Fin N → Bool, aw (cfld h) (pvec lam) σ *
        (f (arr σ) * ovl (σ (clip M p)) (σ (clip M n)) ^ (q.1 + 1)) :=
    Finset.sum_congr rfl fun σ _ => by rw [ovl_comm]
  rw [h5, h6]
  ring

/-- The cavity functional of the overlap array is at most the cavity term. -/
private theorem integral_lamM_le (c : (Fin N → Bool) → ℝ) (a : (Fin N → Bool) → ι → ℝ) (β h : ℝ)
    (M' : ℕ) : ∫ R, lamM h M' (fun i j => β ^ 2 * (R i j : ℝ)) ∂olaw M c a ≤
      cav c a h (bvec β) := by
  rw [integral_olaw]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun σ _ => ?_))
    (lamG_le_cav c a h (bvec β) fun l : Fin (M' + 1) => clip M l)
  congr 1
  exact lamM_eq h M' (fun l => bvec β (σ (clip M l))) fun i j => dotp_bvec β _ _

/-- **The limit law.** Systems with small fluctuations and small increments have a limit law of the
overlaps that satisfies the Ghirlanda–Guerra identities and has a small increment. -/
private theorem exists_limit (β h : ℝ) {A : ℝ} (H : ∀ (P : ℕ) {η : ℝ}, 0 < η →
    ∃ N, 0 < N ∧ ∃ lam : Fin (P + 2) → ℝ, (∀ p, 0 < lam p) ∧
      (∀ p, gdev (cfld h) (pvec (N := N) lam) (pvec (Pi.single p 1)) ≤ η * lam p) ∧
        Real.log 2 + cav (cfld h) (pvec (N := N) lam) h (bvec β) - β ^ 2 / 4 *
          (gmean (cfld h) (pvec (N := N) lam) (pvec (Pi.single 1 1)) / lam 1) ≤ A) :
    ∃ μ : Measure Arr, IsProbabilityMeasure μ ∧ GGArray μ ∧
      ∀ M, ∫ R, lamM h M (fun i j => β ^ 2 * (R i j : ℝ)) ∂μ ≤
        A - Real.log 2 + β ^ 2 / 4 * (1 - ∫ R, (R 0 1 : ℝ) ^ 2 ∂μ) := by
  choose N hN lam hl hg hW using fun i : ℕ =>
    H i (η := 1 / ((i : ℝ) + 1)) (by positivity)
  set μs : ℕ → ProbabilityMeasure Arr := fun i =>
    ⟨olaw (i + 1) (cfld h) (pvec (N := N i) (lam i)), inferInstance⟩ with hμs
  have hcoe : ∀ i, (μs i : Measure Arr) = olaw (i + 1) (cfld h) (pvec (N := N i) (lam i)) :=
    fun i => rfl
  obtain ⟨μ, hμ, F, hF, hFle, hlim⟩ := exists_limit_law μs
    (fun i => by
      rw [hcoe]
      refine ae_olaw _ _ fun σ => ⟨fun x y => ovl_comm _ _, fun x => ovl_self (hN i) _,
        fun n c => ovl_psd (fun x => σ (clip (i + 1) x)) n c⟩)
    (fun ρ hρ n f _ hf => by
      obtain ⟨B, hB⟩ : ∃ B, ∀ k < n, ρ k ≤ B :=
        ⟨(Finset.range n).sup ρ, fun k hk => Finset.le_sup (Finset.mem_range.2 hk)⟩
      filter_upwards [eventually_ge_atTop (max n B)] with i hi
      rw [hcoe]
      exact olaw_exch _ _ hρ (by omega) (fun k hk => (hB k hk).trans (by omega)) hf)
    (fun n p hp f _ hf1 hf q => by
      refine squeeze_zero_norm' (a := fun i : ℕ => 1 / ((i : ℝ) + 1)) ?_
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop (max n q)] with i hi
      rw [hcoe, Real.norm_eq_abs]
      exact olaw_gg (hN i) h (q := ⟨q, by omega⟩) (hl i _) (hg i _) hp (by omega) hf1 hf)
  refine ⟨μ, inferInstance, hμ, fun M => ?_⟩
  have hce : ∀ i j, Continuous fun R : Arr => (R i j : ℝ) := fun i j =>
    continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  have h1 := hlim (fun R => lamM h M fun i j => β ^ 2 * (R i j : ℝ))
    ((continuous_lamM h M).comp (continuous_pi fun i => continuous_pi fun j =>
      continuous_const.mul (hce i j)))
  have h2 := hlim (fun R => (R 0 1 : ℝ) ^ 2) ((hce 0 1).pow 2)
  have h3 : ∀ i, ∫ R, lamM h M (fun x y => β ^ 2 * (R x y : ℝ)) ∂(μs i : Measure Arr) ≤
      A - Real.log 2 + β ^ 2 / 4 * (1 - ∫ R, (R 0 1 : ℝ) ^ 2 ∂(μs i : Measure Arr)) := by
    intro i
    have h4 := integral_lamM_le (M := i + 1) (cfld h) (pvec (N := N i) (lam i)) β h M
    have h5 := gmean_pvec (hN i) h (lam i) 1 (M := i + 2) (z := clip (i + 1) 0) (o := clip (i
      + 1) 1)
      (Nat.zero_min _) (min_eq_left (by omega))
    have h6 : gmean (cfld h) (pvec (N := N i) (lam i)) (pvec (Pi.single 1 1)) / lam i 1 =
        1 - ∫ R, (R 0 1 : ℝ) ^ 2 ∂(μs i : Measure Arr) := by
      rw [h5, mul_div_cancel_left₀ _ (hl i 1).ne', hcoe, integral_olaw]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [arr_apply, ovl_comm, Fin.val_one]
    have h7 := hW i
    rw [h6] at h7
    rw [hcoe] at h7 ⊢
    linarith
  exact le_of_tendsto_of_tendsto' h1 (((h2.const_sub 1).const_mul _).const_add _) h3

end Laws

/-! ### The lower bound -/

section LowerBoundSection

/-- **The lower bound.** The free energy is eventually at least any lower bound of the functional,
up to a small error. -/
private theorem eventually_le_freeEnergy {β : ℝ} (hβ : 0 < β) (h : ℝ) {P₀ : ℝ}
    (hP : ∀ (k : ℕ) (m q : ℕ → ℝ), IsParisiParameter k m q →
      P₀ ≤ parisiFunctional (skCovariance β) h k m q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, P₀ - ε ≤ freeEnergy β h N := by
  by_contra hc
  have hf : ∃ᶠ N : ℕ in atTop, freeEnergy β h N < P₀ - ε := by
    rw [not_eventually] at hc
    exact hc.mono fun N hN => not_le.1 hN
  obtain ⟨μ, _, hμ, hM⟩ := exists_limit β h (A := P₀ - ε / 8)
    fun P η hη => exists_system hβ h hε hf P hη
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (48 * β ^ 2 / ε))
  have hk1 : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hk0 : 0 < k := by exact_mod_cast (zero_lt_one.trans hk1)
  have hk2 := (le_max_right _ _).trans_lt hk
  have h1 := lvl_le_lam hμ β h hk0 hM
  have h2 := parisiFunctional_le hμ β h hk0
  have h3 := hP _ _ _ (isParisiParameter_par (μ := μ) hk0)
  have h4 : 3 * (β ^ 2 / k) < ε / 8 := by
    rw [div_lt_iff₀ hε] at hk2
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end LowerBoundSection

end LowerBound

open Filter Topology MathlibExt.Probability.SherringtonKirkpatrick

/-- **The Parisi formula for the SK model** (Talagrand, *The Parisi formula*, Ann. of Math. 163
(2006), Theorem 1.1, with `ξ(x) = β² x² / 2`). For `β > 0` and every field `h`, the set of values
of the Parisi functional over admissible parameters has a greatest lower bound `P(ξ, h)`, and the
free energy `F_N` of the SK model converges to it. -/
public theorem tendsto_freeEnergy_parisi (β h : ℝ) (hβ : 0 < β) :
    ∃ P₀ : ℝ, IsGLB {P | ∃ (k : ℕ) (m q : ℕ → ℝ), IsParisiParameter k m q ∧
        P = parisiFunctional (skCovariance β) h k m q} P₀ ∧
      Tendsto (fun N : ℕ => freeEnergy β h N) atTop (𝓝 P₀) := by
  set S : Set ℝ := {P | ∃ (k : ℕ) (m q : ℕ → ℝ), IsParisiParameter k m q ∧
    P = parisiFunctional (skCovariance β) h k m q} with hS
  have hne : S.Nonempty := ⟨_, 1, _, _,
    isParisiParameter_replicaSymmetric le_rfl zero_le_one, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨freeEnergy β h 1, ?_⟩
    rintro P ⟨k, m, q, hp, rfl⟩
    exact freeEnergy_le_parisiFunctional β h one_pos hp
  have hglb : IsGLB S (sInf S) := isGLB_csInf hne hbdd
  refine ⟨sInf S, hglb, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlow := LowerBound.eventually_le_freeEnergy hβ h (P₀ := sInf S)
    (fun k m q hp => hglb.1 ⟨k, m, q, hp, rfl⟩) (half_pos hε)
  obtain ⟨P, ⟨k, m, q, hp, rfl⟩, hP⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (sInf S) (half_pos hε))
  filter_upwards [hlow, eventually_ge_atTop 1] with N hN hN1
  have hup := freeEnergy_le_parisiFunctional β h hN1 hp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end MathlibExt.Probability.ParisiFormulaWanted
