/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey.InteriorBoxes
public import MathlibExt.Analysis.PDE.CylinderSobolev
import MathlibExt.Probability.Moments.CorrelationCauchySchwarz
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Local averages and integration by parts with pure weak derivatives

The arguments of the tests are `(y-x)/h`, not `(x-y)/h`: an inward direction at `x`
then samples `y` in the domain. Only the test functions are rescaled.
-/

namespace MathlibExt.Analysis.BoxKernel

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (E partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn)

noncomputable section

variable {n k : ℕ} {Ω : Set (E n)} {a b : Fin n → ℝ} {x : E n} {h r : ℝ}
  {K u g : E n → ℝ}

/-- The normalized average at scale `h` with the translated kernel `K((y-x)/h)` over `Ω`.
The kernel need not be nonnegative. -/
@[expose] public def avg (Ω : Set (E n)) (h : ℝ) (K u : E n → ℝ) (x : E n) : ℝ :=
  (h ^ n)⁻¹ * ∫ y in Ω, u y * K (h⁻¹ • (y - x))

/-- The dyadic difference of a kernel and its mass-preserving dilate. -/
@[expose] public def delta (K : E n → ℝ) (x : E n) : ℝ := K x - 2 ^ n * K ((2 : ℝ) • x)

private lemma pull_smooth (hs : ContDiff ℝ ∞ K) (x : E n) (h : ℝ) :
    ContDiff ℝ ∞ (fun y => K (h⁻¹ • (y - x))) := by
  exact hs.comp (show ContDiff ℝ ∞ (fun y : E n => h⁻¹ • (y - x)) by fun_prop)

private lemma pull_compact (hc : HasCompactSupport K) (x : E n) (hh : 0 < h) :
    HasCompactSupport (fun y => K (h⁻¹ • (y - x))) := by
  exact (hc.comp_smul (inv_ne_zero hh.ne')).comp_homeomorph (Homeomorph.subRight x)

/-- A box test pulled back by `y ↦ (y-x)/h` is a test on `Ω` whenever the box fits at
`x` up to scale `r` and `0 < h ≤ r`. -/
public lemma BoxTest.rescale (hK : BoxTest a b K) (hf : Fits Ω x r a b) (hh : h ∈ Ioc 0 r) :
    IsTestFunctionOn Ω (fun y => K (h⁻¹ • (y - x))) := by
  refine ⟨pull_smooth hK.1 x h, pull_compact hK.2.1 x hh.1, fun y hy => ?_⟩
  have hs : h⁻¹ • (y - x) ∈ tsupport K :=
    tsupport_comp_subset_preimage K (f := fun z => h⁻¹ • (z - x)) (by fun_prop) hy
  have hmem := hf h hh _ (hK.2.2 _ hs)
  rwa [smul_inv_smul₀ hh.1.ne', add_sub_cancel] at hmem

private lemma norm_pull (hs : Continuous K) (hc : HasCompactSupport K) (hh : 0 < h) (x : E n) :
    (eLpNorm (fun y => K (h⁻¹ • (y - x))) 2 volume).toReal =
      Real.sqrt (h ^ n) * (eLpNorm K 2 volume).toReal := by
  have ht : Continuous (fun y => K (h⁻¹ • (y - x))) := by fun_prop
  have h1 : MemLp K 2 volume := hs.memLp_of_hasCompactSupport hc
  have h2 : MemLp (fun y => K (h⁻¹ • (y - x))) 2 volume :=
    ht.memLp_of_hasCompactSupport (pull_compact hc x hh)
  rw [← Lp.norm_toLp _ h2, ← Lp.norm_toLp _ h1, CDIS.norm_toLp_two h2, CDIS.norm_toLp_two h1]
  rw [integral_sub_right_eq_self (fun y => K (h⁻¹ • y) ^ 2) x,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y => K y ^ 2) hh.le,
    finrank_euclideanSpace_fin, smul_eq_mul, Real.sqrt_mul (by positivity)]

/-- For positive scale, a continuous compact kernel and a square-integrable input, the
average at any center is bounded by the product of the two `L²` norms divided by `√(h^n)`.
The input norm is on `Ω` and the kernel norm on the whole space. -/
public theorem abs_avg_le (hs : Continuous K) (hc : HasCompactSupport K) (hh : 0 < h)
    (hu : MemLp u 2 (volume.restrict Ω)) (x : E n) :
    |avg Ω h K u x| ≤ (eLpNorm u 2 (volume.restrict Ω)).toReal *
      (eLpNorm K 2 volume).toReal / Real.sqrt (h ^ n) := by
  let G (y : E n) := K (h⁻¹ • (y - x))
  have hG : MemLp G 2 volume :=
    (show Continuous G by unfold G; fun_prop).memLp_of_hasCompactSupport (pull_compact hc x hh)
  have he := abs_real_inner_le_norm (hu.toLp u) ((hG.restrict Ω).toLp G)
  rw [CDIS.inner_toLp_two hu (hG.restrict Ω), Lp.norm_toLp, Lp.norm_toLp] at he
  have hle := ENNReal.toReal_mono hG.eLpNorm_ne_top
    (eLpNorm_mono_measure G (p := 2) (Measure.restrict_le_self (s := Ω)))
  have ht := he.trans (mul_le_mul_of_nonneg_left hle ENNReal.toReal_nonneg)
  unfold G at ht
  rw [norm_pull hs hc hh x] at ht
  rw [avg, abs_mul, abs_of_pos (by positivity : 0 < (h ^ n)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (h ^ n)⁻¹)).trans_eq ?_
  have heq := Real.sq_sqrt (by positivity : 0 ≤ h ^ n)
  have hp : 0 < Real.sqrt (h ^ n) := by positivity
  field_simp
  rw [heq]
  ring

private lemma integral_pair (hs : Continuous K) (hc : HasCompactSupport K) (hh : 0 < h)
    (hu : MemLp u 2 (volume.restrict Ω)) (x : E n) :
    Integrable (fun y => u y * K (h⁻¹ • (y - x))) (volume.restrict Ω) := by
  have ht : Continuous (fun y => K (h⁻¹ • (y - x))) := by fun_prop
  have hG : MemLp (fun y => K (h⁻¹ • (y - x))) 2 volume :=
    ht.memLp_of_hasCompactSupport (pull_compact hc x hh)
  exact hu.integrable_mul (hG.restrict Ω)

/-- With a continuous compact kernel at positive scale the average of a difference of
square-integrable inputs equals the difference of their averages. -/
public lemma avg_sub (hs : Continuous K) (hc : HasCompactSupport K) (hh : 0 < h)
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) (x : E n) :
    avg Ω h K (u - g) x = avg Ω h K u x - avg Ω h K g x := by
  simp only [avg, Pi.sub_apply, sub_mul]
  rw [integral_sub (integral_pair hs hc hh hu x) (integral_pair hs hc hh hg x), mul_sub]

/-- For a continuous compact kernel, positive scale and square-integrable input, the
dyadic kernel difference gives the difference between averages at `h` and `h/2`. -/
public lemma avg_delta (hs : Continuous K) (hc : HasCompactSupport K) (hh : 0 < h)
    (hu : MemLp u 2 (volume.restrict Ω)) (x : E n) :
    avg Ω h (delta K) u x = avg Ω h K u x - avg Ω (h / 2) K u x := by
  have he (v : E n) : u v * (2 ^ n * K ((2 : ℝ) • h⁻¹ • (v - x))) =
      2 ^ n * (u v * K ((h / 2)⁻¹ • (v - x))) := by
    rw [smul_smul, inv_div, div_eq_mul_inv, mul_left_comm]
  simp only [avg, delta, mul_sub, he]
  rw [integral_sub (integral_pair hs hc hh hu x)
    ((integral_pair hs hc (half_pos hh) hu x).const_mul _), integral_const_mul, mul_sub]
  rw [show ((h / 2) ^ n)⁻¹ = 2 ^ n * (h ^ n)⁻¹ by rw [div_pow, inv_div, div_eq_mul_inv]]
  ring

private lemma partial_pull (hs : ContDiff ℝ ∞ K) (x : E n) (h c : ℝ) (i : Fin n) :
    partialDeriv i (fun y => c * K (h⁻¹ • (y - x))) =
      fun y => (c * h⁻¹) * partialDeriv i K (h⁻¹ • (y - x)) := by
  funext y
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul h⁻¹
  have h2 := (((hs.differentiable (by simp)) _).hasFDerivAt.comp y h1).const_mul c
  unfold partialDeriv
  rw [show fderiv ℝ (fun z => c * K (h⁻¹ • (z - x))) y = _ from h2.fderiv]
  simp [smul_eq_mul, mul_assoc]

private lemma pure_pull (hK : BoxTest a b K) (x : E n) (h : ℝ) (i : Fin n) (k : ℕ) :
    BoxTest a b (mixedDeriv (Pi.single i k) K) ∧
    mixedDeriv (Pi.single i k) (fun y => K (h⁻¹ • (y - x))) =
      fun y => (h ^ k)⁻¹ * mixedDeriv (Pi.single i k) K (h⁻¹ • (y - x)) := by
  simp only [mixedDeriv_pure]
  induction k with
  | zero => simpa using hK
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2,
      partial_pull ih.1.1, pow_succ, mul_inv]
    exact ⟨ih.1.partial i, rfl⟩

/-- If the box fits through scale `r`, `0 < h ≤ r`, and `g` is the weak partial derivative
of `u` in direction `j` on `Ω`, then averaging `g` against the box test equals averaging
`u` against the negative partial derivative of the test divided by `h`. -/
public lemma avg_partial (hK : BoxTest a b K) (hf : Fits Ω x r a b) (hh : h ∈ Ioc 0 r)
    (j : Fin n) (hg : IsWeakPartialDerivOn Ω j u g) :
    avg Ω h K g x = -h⁻¹ * avg Ω h (partialDeriv j K) u x := by
  have he := hg _ (hK.rescale hf hh)
  have hp := partial_pull hK.1 x h 1 j
  simp only [one_mul] at hp
  rw [hp] at he
  simp_rw [mul_left_comm (u _) h⁻¹] at he
  rw [integral_const_mul] at he
  unfold avg
  rw [neg_eq_iff_eq_neg.mp he.symm]
  ring

private lemma avg_pure (hK : BoxTest a b K) (hf : Fits Ω x r a b) (hh : h ∈ Ioc 0 r)
    (i : Fin n) (hg : IsWeakDerivOn Ω (Pi.single i k) u g) :
    avg Ω h (mixedDeriv (Pi.single i k) K) u x = (-h) ^ k * avg Ω h K g x := by
  have he := hg.2.2 _ (hK.rescale hf hh)
  rw [(pure_pull hK x h i k).2] at he
  simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_left_comm (u _) (h ^ k)⁻¹, integral_const_mul] at he
  have he' := congrArg (fun z => h ^ k * z) he
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hh.1.ne')] at he'
  unfold avg
  rw [he', show (-h) ^ k = (-1 : ℝ) ^ k * h ^ k by rw [← mul_pow, neg_one_mul]]
  ring

/-- Suppose the box fits through scale `r`, `0 < h ≤ r`, `u` is square-integrable on `Ω`,
and each `g i` is its pure weak derivative of order `k` in direction `i`. If `K` is the
sum of the corresponding pure derivatives of box tests `H i`, then its average is `(-h)^k`
times the sum of the averages of the `g i` with the respective tests. -/
public theorem avg_of_pure_sum {H g : Fin n → E n → ℝ} (hH : ∀ i, BoxTest a b (H i))
    (hf : Fits Ω x r a b) (hh : h ∈ Ioc 0 r) (hu : MemLp u 2 (volume.restrict Ω))
    (hg : ∀ i, IsWeakDerivOn Ω (Pi.single i k) u (g i))
    (he : ∀ v, K v = ∑ i, mixedDeriv (Pi.single i k) (H i) v) :
    avg Ω h K u x = (-h) ^ k * ∑ i, avg Ω h (H i) (g i) x := by
  have hi (i : Fin n) := (pure_pull (hH i) x h i k).1
  calc
    _ = ∑ i, avg Ω h (mixedDeriv (Pi.single i k) (H i)) u x := by
      simp only [avg, he, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => integral_pair (hi i).1.continuous (hi i).2.1 hh.1 hu x,
        Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => avg_pure (hH i) hf hh i (hg i)

end

end MathlibExt.Analysis.BoxKernel
