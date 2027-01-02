/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import MathlibExt.Analysis.InnerProductSpace.HardySpace
import MathlibExt.Analysis.InnerProductSpace.LpShiftOperator
import MathlibExt.Analysis.InnerProductSpace.WoldDecomposition

/-!
# Intersections of finitely generated ideals of `H^∞`

`HInfinity` is the ring `H^∞` of bounded holomorphic functions on the open unit disc. This file
proves that the intersection of two finitely generated ideals of `H^∞` is finitely generated, which
answers a question of L. A. Rubel.

## Main declarations

* `HInfinity`: the ring `H^∞` of bounded holomorphic functions on the open unit disc.
* `RubelProblem524_holds`: the intersection of two finitely generated ideals of `H^∞` is finitely
  generated.
-/

namespace MathlibExt.Analysis.RubelHInfinityCoherenceWanted

@[expose] public section

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-5024`), CC BY 4.0, Research Problems in Function Theory,
Problem 5.24 (L. A. Rubel): is the intersection of two finitely generated
ideals in H∞ finitely generated?

H∞ is modeled extensionally on the disc: elements are functions on the
subtype `Disc`, so equality and the ring operations cannot see off-disc
values. Analyticity is witnessed by an ambient function differentiable on
the ball and agreeing on the disc.
-/

/-- **The open unit disc.** The open unit disc
$\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$, the open ball of radius $1$ about $0$ in
$\mathbb{C}$, taken as a space in its own right whose points are the points of the disc. -/
abbrev Disc : Type := ↥(Metric.ball (0 : ℂ) 1)

/-- **Membership in $H^\infty$ of the unit disc.** A complex-valued function $f$ on the open unit
disc $\mathbb{D}$ belongs to $H^\infty$ when there is a function $F : \mathbb{C} \to \mathbb{C}$
that is complex differentiable on $\mathbb{D}$ and satisfies $f(z) = F(z)$ for every
$z \in \mathbb{D}$, and there is a real number $C \ge 0$ with $|f(z)| \le C$ for every
$z \in \mathbb{D}$.

Source: [AMR-022-5024], Research Problems in Function Theory, Problem 5.24. -/
def IsHInf (f : Disc → ℂ) : Prop :=
  (∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) ∧
    ∀ z : Disc, f z = F z.val) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Disc, ‖f z‖ ≤ C

/-- **The ring $H^\infty$ as a subring of functions on the disc.** $H^\infty$ is the subring of
the ring of all complex-valued functions on the open unit disc $\mathbb{D}$, under pointwise
addition and multiplication, consisting of the functions that belong to $H^\infty$: those that
agree on $\mathbb{D}$ with a function $\mathbb{C} \to \mathbb{C}$ complex differentiable on
$\mathbb{D}$ and are bounded on $\mathbb{D}$.

Source: [AMR-022-5024], Research Problems in Function Theory, Problem 5.24. -/
def HInfinitySubring : Subring (Disc → ℂ) where
  carrier := {f | IsHInf f}
  zero_mem' := by
    show IsHInf 0
    refine ⟨⟨0, differentiableOn_const _, ?_⟩, 0, le_refl 0, ?_⟩
    · intro z; simp
    · intro z; simp
  one_mem' := by
    show IsHInf 1
    refine ⟨⟨1, differentiableOn_const _, ?_⟩, 1, zero_le_one, ?_⟩
    · intro z; simp
    · intro z; simp
  add_mem' := fun {f g} hf hg => by
    show IsHInf (f + g)
    obtain ⟨⟨F, hFd, hFeq⟩, C1, hC1, hb1⟩ := hf
    obtain ⟨⟨G, hGd, hGeq⟩, C2, hC2, hb2⟩ := hg
    refine ⟨⟨F + G, hFd.add hGd, ?_⟩, C1 + C2, add_nonneg hC1 hC2, ?_⟩
    · intro z
      show (f + g) z = (F + G) z.val
      rw [Pi.add_apply, hFeq z, hGeq z, Pi.add_apply]
    · intro z
      calc ‖(f + g) z‖ = ‖f z + g z‖ := by rw [Pi.add_apply]
        _ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
        _ ≤ C1 + C2 := add_le_add (hb1 z) (hb2 z)
  mul_mem' := fun {f g} hf hg => by
    show IsHInf (f * g)
    obtain ⟨⟨F, hFd, hFeq⟩, C1, hC1, hb1⟩ := hf
    obtain ⟨⟨G, hGd, hGeq⟩, C2, hC2, hb2⟩ := hg
    refine ⟨⟨F * G, hFd.mul hGd, ?_⟩, C1 * C2, mul_nonneg hC1 hC2, ?_⟩
    · intro z
      show (f * g) z = (F * G) z.val
      rw [Pi.mul_apply, hFeq z, hGeq z, Pi.mul_apply]
    · intro z
      calc ‖(f * g) z‖ = ‖f z‖ * ‖g z‖ := by rw [Pi.mul_apply, norm_mul]
        _ ≤ C1 * C2 := mul_le_mul (hb1 z) (hb2 z) (norm_nonneg _) hC1
  neg_mem' := fun {f} hf => by
    show IsHInf (-f)
    obtain ⟨⟨F, hFd, hFeq⟩, C, hC, hb⟩ := hf
    refine ⟨⟨-F, hFd.neg, ?_⟩, C, hC, ?_⟩
    · intro z
      show (-f) z = (-F) z.val
      rw [Pi.neg_apply, hFeq z, Pi.neg_apply]
    · intro z
      calc ‖(-f) z‖ = ‖f z‖ := by rw [Pi.neg_apply, norm_neg]
        _ ≤ C := hb z

/-- **Elements of $H^\infty$.** The space whose points are the members of the subring $H^\infty$
of complex-valued functions on the open unit disc $\mathbb{D}$, that is, the bounded functions
on $\mathbb{D}$ that agree on $\mathbb{D}$ with a function complex differentiable there.

Source: [AMR-022-5024], Research Problems in Function Theory, Problem 5.24. -/
def HInfinity : Type := ↥HInfinitySubring

/-- Commutative ring structure on H∞ inherited from its subring construction
([AMR-022-5024], Problem 5.24). -/
instance : CommRing HInfinity :=
  inferInstanceAs (CommRing ↥HInfinitySubring)

/-- **Rubel's problem on intersections of finitely generated ideals in $H^\infty$.** The
statement that for any two finitely generated ideals $I$ and $J$ of the commutative ring
$H^\infty$ of bounded holomorphic functions on the open unit disc, the intersection $I \cap J$ is
finitely generated.

Rubel asked whether this statement is true.

Source: [AMR-022-5024], Research Problems in Function Theory, Problem 5.24 (L. A. Rubel). -/
def RubelProblem524 : Prop :=
  ∀ I J : Ideal HInfinity, I.FG → J.FG → (I ⊓ J).FG

end

open AddCircle Filter MeasureTheory Metric Topology
open MathlibExt.Analysis.InnerProductSpace.HardySpace
open MathlibExt.Analysis.InnerProductSpace.LpShiftOperator
open MathlibExt.Analysis.InnerProductSpace.WoldDecomposition
open scoped ComplexConjugate ENNReal InnerProduct _root_.InnerProductSpace lp

/-! ### Norms of power series with square-summable coefficients -/

/-- **Parseval's identity on a circle.** If `∑ b n * z ^ n` converges to `g z` for `‖z‖ < 1` and
`0 < r < 1`, then `∑ ‖b n * r ^ n‖ ^ 2` is the squared `L²` norm of `g` on the circle of radius `r`,
with its normalized measure. -/
private lemma exists_hasSum_norm_sq_circle {b : ℕ → ℂ} {g : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hb : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => b n * z ^ n) (g z)) :
    ∃ G : C(UnitAddCircle, ℂ), (∀ t, G t = g (r * fourier 1 t)) ∧
      HasSum (fun n => ‖b n * r ^ n‖ ^ 2) (‖ContinuousMap.toLp 2 haarAddCircle ℂ G‖ ^ 2) := by
  have hr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg hr0.le]
  have hsum : Summable fun n : ℕ => (b n * r ^ n) • (fourier (n : ℤ) : C(UnitAddCircle, ℂ)) :=
    .of_norm (by simpa [norm_smul, fourier_norm] using (hb r hr).summable.norm)
  refine ⟨_, fun t => (hsum.hasSum.mapL (ContinuousMap.evalCLM ℂ t)).unique ?_, ?_⟩
  · convert hb (r * fourier 1 t) (by simpa [fourier_apply] using hr) using 2 with n
    simp [mul_pow, fourier_apply, AddCircle.toCircle_nsmul, mul_assoc]
  · refine ((hsum.hasSum.mapL (ContinuousMap.toLp 2 haarAddCircle ℂ)).norm.pow 2).congr fun s => ?_
    have horth := (orthonormal_fourier (T := 1)).comp _ Nat.cast_injective
    simpa using horth.orthogonalFamily.norm_sum (fun n => b n * r ^ n) s

/-- If a power series is bounded in modulus on the disc by `C` times an `H²` function `a`, then the
squared moduli of its coefficients have partial sums at most `(C * ‖a‖) ^ 2`. -/
private lemma sum_norm_sq_le {b : ℕ → ℂ} {g : ℂ → ℂ} {a : ℓ²(ℕ, ℂ)} {C : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => b n * z ^ n) (g z))
    (hle : ∀ (z : ℂ) (hz : ‖z‖ < 1), ‖g z‖ ≤ C * ‖hardyEval z hz a‖) (s : Finset ℕ) :
    ∑ n ∈ s, ‖b n‖ ^ 2 ≤ (C * ‖a‖) ^ 2 := by
  have hcont : Continuous fun r : ℝ => ∑ n ∈ s, ‖b n * (r : ℂ) ^ n‖ ^ 2 := by fun_prop
  have hlim : Tendsto (fun r : ℝ => ∑ n ∈ s, ‖b n * (r : ℂ) ^ n‖ ^ 2) (𝓝[<] 1)
      (𝓝 (∑ n ∈ s, ‖b n‖ ^ 2)) := by
    simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
  have hr : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg hr0.le]
  obtain ⟨G, hG, hGsum⟩ := exists_hasSum_norm_sq_circle hr0 hr1 hb
  obtain ⟨A, hA, hAsum⟩ := exists_hasSum_norm_sq_circle hr0 hr1 fun z hz =>
    (summable_hardyEval_terms z hz a).hasSum
  have hGA : ‖ContinuousMap.toLp 2 haarAddCircle ℂ G‖ ≤
      C * ‖ContinuousMap.toLp 2 haarAddCircle ℂ A‖ := by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle G,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle A] with t hGt hAt
    have ht : ‖(r : ℂ) * fourier 1 t‖ < 1 := by simpa [fourier_apply] using hr
    rw [hGt, hAt, hG, hA, ← hardyEval_eq_tsum _ ht]
    exact hle _ ht
  have ha : HasSum (fun n => ‖a n‖ ^ 2) (‖a‖ ^ 2) := by
    simpa using lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) a
  have hAa : ‖ContinuousMap.toLp 2 haarAddCircle ℂ A‖ ^ 2 ≤ ‖a‖ ^ 2 := by
    refine hasSum_le (fun n => ?_) hAsum ha
    rw [norm_mul, norm_pow]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr.le)
  calc _ ≤ ‖ContinuousMap.toLp 2 haarAddCircle ℂ G‖ ^ 2 :=
        sum_le_hasSum s (fun _ _ => by positivity) hGsum
    _ ≤ (C * ‖ContinuousMap.toLp 2 haarAddCircle ℂ A‖) ^ 2 := by gcongr
    _ ≤ (C * ‖a‖) ^ 2 := by rw [mul_pow, mul_pow]; gcongr

/-- A bounded holomorphic function on the disc belongs to `H²`. -/
private lemma exists_hardyEval_eq {h : Disc → ℂ} (hh : IsHInf h) :
    ∃ a : ℓ²(ℕ, ℂ), ∀ z : Disc, hardyEval z (mem_ball_zero_iff.mp z.2) a = h z := by
  obtain ⟨⟨F, hF, hFh⟩, C, hC, hbound⟩ := hh
  have hsum (z : ℂ) (hz : ‖z‖ < 1) :
      HasSum (fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0 * z ^ n) (F z) := by
    convert Complex.hasSum_taylorSeries_on_ball hF (mem_ball_zero_iff.mpr hz) using 2 with n
    simp only [sub_zero, smul_eq_mul]
    ring
  have hle := sum_norm_sq_le (a := lp.single 2 0 1) (C := C) hsum fun z hz => by
    simpa [hardyEval_single, ← hFh ⟨z, mem_ball_zero_iff.mpr hz⟩] using
      hbound ⟨z, mem_ball_zero_iff.mpr hz⟩
  refine ⟨⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n F 0, memℓp_gen' fun s => by
    simpa using hle s⟩, fun z => ?_⟩
  rw [hardyEval_eq_tsum, hFh]
  exact (hsum z (mem_ball_zero_iff.mp z.2)).tsum_eq

/-- An `H²` function that is bounded on the disc belongs to `H^∞`. -/
private lemma isHInf_hardyEval {a : ℓ²(ℕ, ℂ)} {C : ℝ}
    (hC : ∀ z : Disc, ‖hardyEval z (mem_ball_zero_iff.mp z.2) a‖ ≤ C) :
    IsHInf fun z : Disc => hardyEval z (mem_ball_zero_iff.mp z.2) a := by
  refine ⟨⟨fun w => ∑' n, a n * w ^ n, fun w hw => ?_, fun z => hardyEval_eq_tsum _ _ a⟩, C,
    (norm_nonneg _).trans (hC ⟨0, by simp⟩), hC⟩
  obtain ⟨r, hwr, hr1⟩ := exists_between (mem_ball_zero_iff.mp hw)
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hwr.le
  have hdiff : DifferentiableOn ℂ (fun w => ∑' n, a n * w ^ n) (ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hr0 hr1).mul_left ‖a‖) (fun n => by fun_prop) isOpen_ball
      fun n w hw => by
        rw [norm_mul, norm_pow]
        gcongr
        exacts [abs_coeff_le_norm a n, (mem_ball_zero_iff.mp hw).le]
  exact (hdiff.differentiableAt (isOpen_ball.mem_nhds (by simpa using hwr))).differentiableWithinAt

/-! ### Isometries with a finite-dimensional wandering subspace -/

section Isometry

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {V : K →ₗᵢ[ℂ] K}
  {w : ℂ} {e q : K} {φ : K →L[ℂ] ℂ}

/-- A wandering vector is orthogonal to the range of `V`. -/
private lemma inner_map_eq_zero (he : e ∈ wanderingSub V) (x : K) : ⟪e, V x⟫_ℂ = 0 := by
  simpa using inner_pow_wandering V one_pos e he x

/-- If `(1 - conj w • V) q` is a wandering vector, then `⟪q, ·⟫` turns `V` into multiplication
by `w`. -/
private lemma inner_map_of_sub_smul_eq (he : e ∈ wanderingSub V) (hq : q - conj w • V q = e)
    (x : K) : ⟪q, V x⟫_ℂ = w * ⟪q, x⟫_ℂ := by
  have h := inner_map_eq_zero he x
  rw [← hq, inner_sub_left, inner_smul_left, V.inner_map_map, Complex.conj_conj] at h
  exact sub_eq_zero.mp h

/-- The norm of `(1 - conj w • V)⁻¹ e` for a wandering vector `e`. -/
private lemma sqrt_mul_norm_of_sub_smul_eq (hw : ‖w‖ < 1) (he : e ∈ wanderingSub V)
    (hq : q - conj w • V q = e) : √(1 - ‖w‖ ^ 2) * ‖q‖ = ‖e‖ := by
  have hw2 : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg w) hw.le)
  have h := wold_norm_sq V 1 (fun _ => e) (fun _ => he) (conj w • q) q (by simp [← hq])
  rw [Finset.sum_range_one, norm_smul, RCLike.norm_conj] at h
  rw [← sq_eq_sq₀ (by positivity) (norm_nonneg _), mul_pow, Real.sq_sqrt hw2]
  linarith

/-- The values of a functional `φ` that turns `V` into multiplication by `w` at `q` and at
`(1 - conj w • V) q`. -/
private lemma norm_apply_of_sub_smul_eq (hw : ‖w‖ < 1) (hφ : ∀ x, φ (V x) = w * φ x)
    (hq : q - conj w • V q = e) : ‖φ e‖ = √(1 - ‖w‖ ^ 2) ^ 2 * ‖φ q‖ := by
  have hw2 : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg w) hw.le)
  have h : φ e = (1 - ‖w‖ ^ 2 : ℝ) * φ q := by
    rw [← hq, map_sub, map_smul, hφ, smul_eq_mul, ← mul_assoc, Complex.conj_mul']
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_of_nonneg hw2, Real.sq_sqrt hw2]

variable [CompleteSpace K]

private lemma isUnit_one_sub_smul {A : K →L[ℂ] K} (hA : ‖A‖ ≤ 1) (hw : ‖w‖ < 1) :
    IsUnit (1 - w • A) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hA).trans_lt hw

variable (V) in
private lemma exists_sub_smul_eq (hw : ‖w‖ < 1) (x : K) : ∃ y, y - conj w • V y = x := by
  have h := isUnit_one_sub_smul V.norm_toContinuousLinearMap_le ((RCLike.norm_conj w).trans_lt hw)
  exact ⟨Ring.inverse (1 - conj w • V.toContinuousLinearMap) x, by
    simpa using congr($(Ring.mul_inverse_cancel _ h) x)⟩

variable (V) in
/-- The coefficients `⟪(1 - conj w • V)⁻¹ e, x⟫` depend holomorphically on `w`. -/
private lemma exists_differentiableOn_inner (e x : K) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
      ∀ w ∈ ball (0 : ℂ) 1, ∀ q, q - conj w • V q = e → F w = ⟪q, x⟫_ℂ := by
  have hunit (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1) : IsUnit (1 - w • V.toContinuousLinearMap†) :=
    isUnit_one_sub_smul (by simpa using V.norm_toContinuousLinearMap_le) (mem_ball_zero_iff.mp hw)
  refine ⟨fun w => ⟪e, Ring.inverse (1 - w • V.toContinuousLinearMap†) x⟫_ℂ, ?_, ?_⟩
  · have h : DifferentiableOn ℂ
        (fun w : ℂ => Ring.inverse (1 - w • V.toContinuousLinearMap†)) (ball 0 1) :=
      DifferentiableOn.inverse (by fun_prop) hunit
    exact (innerSL ℂ e).differentiable.comp_differentiableOn
      (h.clm_apply (differentiableOn_const _))
  · intro w hw q hq
    set y := Ring.inverse (1 - w • V.toContinuousLinearMap†) x
    have hy : y - w • (V.toContinuousLinearMap†) y = x := by
      simpa using congr($(Ring.mul_inverse_cancel _ (hunit w hw)) x)
    change ⟪e, y⟫_ℂ = ⟪q, x⟫_ℂ
    rw [← hy, inner_sub_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, ← hq,
      inner_sub_left, inner_smul_left, Complex.conj_conj, LinearIsometry.coe_toContinuousLinearMap]

/-- A functional that turns `V` into multiplication by `w`, where `‖w‖ < 1`, is determined by its
values on the wandering subspace. -/
private lemma eq_zero_of_wandering (hw : ‖w‖ < 1) (hφ : ∀ x, φ (V x) = w * φ x)
    (h0 : ∀ e ∈ wanderingSub V, φ e = 0) : φ = 0 := by
  have hle : ‖φ‖ ≤ ‖w‖ * ‖φ‖ := by
    refine φ.opNorm_le_bound (by positivity) fun x => ?_
    obtain ⟨e, he, y, rfl⟩ := exists_wandering_add_range V x
    have hy : ‖y‖ ^ 2 ≤ ‖e + V y‖ ^ 2 := by
      rw [wold_norm_sq V 1 (fun _ => e) (fun _ => he) y (e + V y) (by simp)]
      exact le_add_of_nonneg_left (by positivity)
    rw [map_add, h0 e he, zero_add, hφ, norm_mul, mul_assoc]
    gcongr
    exact φ.le_opNorm_of_le (le_of_sq_le_sq hy (norm_nonneg _))
  by_contra h
  nlinarith [norm_pos_iff.mpr h]

/-- A functional `φ` that turns `V` into multiplication by `w` is the combination of the functionals
`⟪(1 - conj w • V)⁻¹ e j, ·⟫` with coefficients `φ (e j)`, for an orthonormal basis `e` of the
wandering subspace. -/
private lemma apply_eq_sum {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ (wanderingSub V))
    (hw : ‖w‖ < 1) {q : ι → K} (hq : ∀ j, q j - conj w • V (q j) = e j)
    (hφ : ∀ x, φ (V x) = w * φ x) (x : K) : φ x = ∑ j, ⟪q j, x⟫_ℂ * φ (e j) := by
  have h : φ - ∑ j, φ (e j) • innerSL ℂ (q j) = 0 := by
    refine eq_zero_of_wandering (V := V) hw (fun x => ?_) fun y hy => ?_
    · simp [hφ, inner_map_of_sub_smul_eq (e _).2 (hq _), Finset.mul_sum, mul_sub, mul_left_comm]
    · have hqy (j : ι) : ⟪q j, y⟫_ℂ = ⟪(e j : K), y⟫_ℂ := by
        rw [← hq j, inner_sub_left, inner_smul_left, ← inner_conj_symm (V (q j)),
          inner_map_eq_zero hy]
        simp
      have hy' := congr(φ $(congrArg Subtype.val (e.sum_repr' ⟨y, hy⟩)))
      simp only [Submodule.coe_sum, map_sum, Submodule.coe_smul, map_smul] at hy'
      simp [hqy, ← hy', mul_comm]
  simpa [sub_eq_zero, mul_comm] using congr($h x)

end Isometry

/-! ### Relations between bounded holomorphic functions -/

/-- Evaluation at a point of the disc, as a ring homomorphism on `H^∞`. -/
private def evalHom (z : Disc) : HInfinity →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) z).comp HInfinitySubring.subtype

/-- A bounded holomorphic function, as an element of `H^∞`. -/
private def ofIsHInf (g : Disc → ℂ) (hg : IsHInf g) : HInfinity := ⟨g, hg⟩

private lemma evalHom_ofIsHInf {g : Disc → ℂ} (hg : IsHInf g) (z : Disc) :
    evalHom z (ofIsHInf g hg) = g z := rfl

/-- An element of `H^∞` that vanishes away from the origin is zero. -/
private lemma eq_zero_of_evalHom {g : HInfinity} (hg : ∀ z : Disc, (z : ℂ) ≠ 0 → evalHom z g = 0) :
    g = 0 := by
  obtain ⟨⟨F, hF, hFg⟩, -⟩ := g.2
  have h0 : F 0 = 0 := by
    have hcont : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) :=
      (hF.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hcont (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)]
      with z hz hz1
    exact ((hFg ⟨z, hz1⟩).symm.trans (hg ⟨z, hz1⟩ hz)).symm
  refine Subtype.ext (funext fun z => ?_)
  rcases eq_or_ne (z : ℂ) 0 with hz | hz
  · rw [hFg z, hz, h0]
    rfl
  · exact hg z hz

/-- A criterion for a submodule `M` of `(H^∞)^ι` to be finitely generated. The elements of `M` are
the bounded functions among the `z ↦ (φ z i x)_i`, where `x` runs over a Hilbert space `K` with an
isometry `V` whose wandering subspace is finite-dimensional, and each `φ z i` is a functional on `K`
that turns `V` into multiplication by `z`. -/
private lemma fg_of_isometry {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (V : K →ₗᵢ[ℂ] K) [FiniteDimensional ℂ (wanderingSub V)] {ι : Type*}
    {φ : Disc → ι → K →L[ℂ] ℂ} (hφ : ∀ z i x, φ z i (V x) = z * φ z i x)
    (hle : ∀ z i x, ‖φ z i x‖ ≤ ‖x‖ / √(1 - ‖(z : ℂ)‖ ^ 2))
    {M : Submodule HInfinity (ι → HInfinity)}
    (hbdd : ∀ x C, (∀ z i, ‖φ z i x‖ ≤ C) → ∃ h ∈ M, ∀ z i, evalHom z (h i) = φ z i x)
    (hM : ∀ h ∈ M, ∃ x, (∀ z i, φ z i x = evalHom z (h i)) ∧ ∃ C, ∀ (z : Disc) (y : K),
      y - conj (z : ℂ) • V y = x → √(1 - ‖(z : ℂ)‖ ^ 2) * ‖y‖ ≤ C) : M.FG := by
  let e := stdOrthonormalBasis ℂ (wanderingSub V)
  -- The vectors `e j` give bounded functions, which generate `M`.
  have hE (j) : ∃ h ∈ M, ∀ z i, evalHom z (h i) = φ z i (e j) := by
    refine hbdd (e j) ‖(e j : K)‖ fun z i => ?_
    have hz := mem_ball_zero_iff.mp z.2
    have hs : 0 < √(1 - ‖(z : ℂ)‖ ^ 2) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero))
    obtain ⟨q, hq⟩ := exists_sub_smul_eq V hz (e j : K)
    rw [norm_apply_of_sub_smul_eq hz (hφ z i) hq, ← sqrt_mul_norm_of_sub_smul_eq hz (e j).2 hq]
    calc _ ≤ √(1 - ‖(z : ℂ)‖ ^ 2) ^ 2 * (‖q‖ / √(1 - ‖(z : ℂ)‖ ^ 2)) := by gcongr; exact hle z i q
      _ = _ := by field_simp
  choose E hEM hE using hE
  suffices h : M = Submodule.span HInfinity (Set.range E) from
    h ▸ Submodule.fg_span (Set.finite_range E)
  refine le_antisymm (fun h hh => ?_) (Submodule.span_le.mpr (Set.range_subset_iff.mpr hEM))
  obtain ⟨x, hx, C, hC⟩ := hM h hh
  -- The coefficients of `x` with respect to the `e j` are bounded holomorphic functions.
  have hu (j) : ∃ u : HInfinity, ∀ (z : Disc) (q : K), q - conj (z : ℂ) • V q = e j →
      evalHom z u = ⟪q, x⟫_ℂ := by
    obtain ⟨F, hF, hFq⟩ := exists_differentiableOn_inner V (e j : K) x
    have hbound (z : Disc) : ‖F z‖ ≤ C := by
      have hz := mem_ball_zero_iff.mp z.2
      obtain ⟨q, hq⟩ := exists_sub_smul_eq V hz (e j : K)
      obtain ⟨y, hy⟩ := exists_sub_smul_eq V hz x
      rw [hFq z z.2 q hq]
      calc ‖⟪q, x⟫_ℂ‖ = √(1 - ‖(z : ℂ)‖ ^ 2) ^ 2 * ‖⟪q, y⟫_ℂ‖ :=
            norm_apply_of_sub_smul_eq (φ := innerSL ℂ q) hz
              (inner_map_of_sub_smul_eq (e j).2 hq) hy
        _ ≤ √(1 - ‖(z : ℂ)‖ ^ 2) ^ 2 * (‖q‖ * ‖y‖) := by gcongr; exact norm_inner_le_norm q y
        _ = √(1 - ‖(z : ℂ)‖ ^ 2) * ‖q‖ * (√(1 - ‖(z : ℂ)‖ ^ 2) * ‖y‖) := by ring
        _ ≤ C := by
            rw [sqrt_mul_norm_of_sub_smul_eq hz (e j).2 hq, Submodule.norm_coe,
              e.norm_eq_one, one_mul]
            exact hC z y hy
    exact ⟨ofIsHInf (fun z => F z) ⟨⟨F, hF, fun _ => rfl⟩, C,
      (norm_nonneg _).trans (hbound ⟨0, by simp⟩), hbound⟩, fun z => hFq z z.2⟩
  choose u hu using hu
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨u, funext fun i => Subtype.ext (funext fun z => ?_)⟩
  have hz := mem_ball_zero_iff.mp z.2
  choose q hq using fun j => exists_sub_smul_eq V hz (e j : K)
  change evalHom z ((∑ j, u j • E j) i) = evalHom z (h i)
  rw [← hx, apply_eq_sum e hz hq (hφ z i) x, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hu j z _ (hq j), hE]

section Relations

variable {ι : Type*} [Fintype ι]

/-- The Hilbert space `H²` of the disc with values in `ℂ^ι`, modelled by Taylor coefficients. -/
private abbrev HardyVec (ι : Type*) : Type _ := PiLp 2 fun _ : ι => ℓ²(ℕ, ℂ)

/-- Evaluation of the `i`-th component at a point of the disc. -/
private noncomputable def evalVec (z : Disc) (i : ι) : HardyVec ι →L[ℂ] ℂ :=
  hardyEvalCLM z (mem_ball_zero_iff.mp z.2) ∘L PiLp.proj 2 _ i

/-- Multiplication by the coordinate function. -/
private noncomputable def shiftVec : HardyVec ι →ₗᵢ[ℂ] HardyVec ι where
  toFun x := WithLp.toLp 2 fun i => shiftCLM (x i)
  map_add' x y := by ext i : 1; simp
  map_smul' c x := by ext i : 1; simp
  norm_map' x := by simp [PiLp.norm_eq_of_L2, norm_shiftCLM_apply]

private lemma evalVec_shiftVec (z : Disc) (i : ι) (x : HardyVec ι) :
    evalVec z i (shiftVec x) = z * evalVec z i x := by
  have hz := mem_ball_zero_iff.mp z.2
  change hardyEval z hz (shiftCLM (x i)) = z * hardyEval z hz (x i)
  rw [hardyEval_eq_tsum, hardyEval_eq_tsum, (summable_hardyEval_terms z hz _).tsum_eq_zero_add,
    ← tsum_mul_left]
  simp only [shiftCLM_apply, shiftFun_zero, shiftFun_succ, zero_mul, zero_add]
  exact tsum_congr fun n => by ring

/-- The closed subspace of the `x` in `H²` with `∑ i, f i * x i = 0` away from the origin. Leaving
out the origin makes it plain that the subspace is stable under division by the coordinate
function. -/
private noncomputable def relations (f : ι → HInfinity) : Submodule ℂ (HardyVec ι) :=
  ⨅ z : {z : Disc // (z : ℂ) ≠ 0}, (∑ i, evalHom z.1 (f i) • evalVec z.1 i).ker

variable {f : ι → HInfinity}

private lemma mem_relations {x : HardyVec ι} : x ∈ relations f ↔
    ∀ z : Disc, (z : ℂ) ≠ 0 → ∑ i, evalHom z (f i) * evalVec z i x = 0 := by
  simp [relations, Submodule.mem_iInf]

private lemma shiftVec_mem_relations {x : HardyVec ι} :
    shiftVec x ∈ relations f ↔ x ∈ relations f := by
  simp only [mem_relations, evalVec_shiftVec, mul_left_comm _ (_ : ℂ), ← Finset.mul_sum]
  exact forall₂_congr fun z hz => by simp [hz]

private instance instCompleteSpaceRelations : CompleteSpace (relations f) := by
  refine IsClosed.completeSpace_coe (hs := ?_)
  rw [relations, Submodule.coe_iInf]
  exact isClosed_iInter fun z => ContinuousLinearMap.isClosed_ker _

variable (f) in
/-- Multiplication by the coordinate function on `relations f`. -/
private noncomputable def shiftRel : relations f →ₗᵢ[ℂ] relations f where
  toFun x := ⟨shiftVec x, shiftVec_mem_relations.mpr x.2⟩
  map_add' x y := Subtype.ext (map_add shiftVec (x : HardyVec ι) y)
  map_smul' c x := Subtype.ext (map_smul shiftVec c (x : HardyVec ι))
  norm_map' x := shiftVec.norm_map (x : HardyVec ι)

private lemma eq_zero_of_mem_wanderingSub {x : relations f} (hx : x ∈ wanderingSub (shiftRel f))
    (h0 : ∀ i, (x : HardyVec ι) i 0 = 0) : x = 0 := by
  have hy : shiftVec (WithLp.toLp 2 fun i => backwardCLM ((x : HardyVec ι) i)) = x := by
    ext i n
    change (shiftCLM ∘L backwardCLM) ((x : HardyVec ι) i) n = _
    rw [shift_comp_backward_apply]
    split_ifs with hn
    · rw [hn, h0]
    · rfl
  have hmem : shiftRel f ⟨_, shiftVec_mem_relations.mp (hy ▸ x.2)⟩ = x := Subtype.ext hy
  exact inner_self_eq_zero.mp (hmem ▸ inner_map_eq_zero (hmem ▸ hx) _)

private instance instFiniteDimensionalWanderingSub :
    FiniteDimensional ℂ (wanderingSub (shiftRel f)) := by
  let L : wanderingSub (shiftRel f) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun x i => ((x : relations f) : HardyVec ι) i 0
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero L).mpr fun x hx => ?_)
  exact Subtype.ext (eq_zero_of_mem_wanderingSub x.2 fun i => congr_fun hx i)

variable (f) in
/-- Evaluation of the `i`-th component of a relation at a point of the disc. -/
private noncomputable def evalRel (z : Disc) (i : ι) : relations f →L[ℂ] ℂ :=
  evalVec z i ∘L (relations f).subtypeL

private lemma evalRel_shiftRel (z : Disc) (i : ι) (x : relations f) :
    evalRel f z i (shiftRel f x) = z * evalRel f z i x := evalVec_shiftVec z i x

private lemma norm_evalRel_le (z : Disc) (i : ι) (x : relations f) :
    ‖evalRel f z i x‖ ≤ ‖x‖ / √(1 - ‖(z : ℂ)‖ ^ 2) :=
  (norm_hardyEval_le _ (mem_ball_zero_iff.mp z.2) _).trans
    (by gcongr; exact PiLp.norm_apply_le (x : HardyVec ι) i)

private lemma isHInf_evalRel {x : relations f} {i : ι} {C : ℝ}
    (hC : ∀ z, ‖evalRel f z i x‖ ≤ C) : IsHInf fun z => evalRel f z i x :=
  isHInf_hardyEval hC

/-- If the components of `x` are bounded by the `C i` on the disc, then the norm of
`(1 - conj z • V)⁻¹ x`, for `V` the multiplication by the coordinate function, is at most
`√(∑ i, C i ^ 2) / √(1 - ‖z‖ ^ 2)`. -/
private lemma sqrt_mul_norm_le_of_sub_smul_eq {x y : relations f} {C : ι → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hx : ∀ z i, ‖evalRel f z i x‖ ≤ C i) (z : Disc) (hy : y - conj (z : ℂ) • shiftRel f y = x) :
    √(1 - ‖(z : ℂ)‖ ^ 2) * ‖y‖ ≤ √(∑ i, C i ^ 2) := by
  have hz := mem_ball_zero_iff.mp z.2
  have hpos : 0 < 1 - ‖(z : ℂ)‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz two_ne_zero)
  -- Componentwise, `y` is `x` times the Szegő kernel at `z`.
  have hle (i : ι) (s : Finset ℕ) :
      ∑ n ∈ s, ‖(y : HardyVec ι) i n‖ ^ 2 ≤ (C i * ‖szegoKernel z hz‖) ^ 2 := by
    refine sum_norm_sq_le (fun ζ hζ => (summable_hardyEval_terms ζ hζ _).hasSum) (fun ζ hζ => ?_) s
    let ζ' : Disc := ⟨ζ, mem_ball_zero_iff.mpr hζ⟩
    have h1 : 1 - ζ * conj (z : ℂ) ≠ 0 := by
      refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg ζ, norm_nonneg (z : ℂ)]
    have h2 : (1 - ζ * conj (z : ℂ)) * evalRel f ζ' i y = evalRel f ζ' i x := by
      rw [← hy, map_sub, map_smul, evalRel_shiftRel, smul_eq_mul]
      ring
    rw [← hardyEval_eq_tsum _ hζ]
    change ‖evalRel f ζ' i y‖ ≤ C i * ‖⟪szegoKernel ζ hζ, szegoKernel z hz⟫_ℂ‖
    rw [inner_szegoKernel_szegoKernel, norm_inv, ← div_eq_mul_inv,
      le_div_iff₀ (norm_pos_iff.mpr h1), mul_comm, ← norm_mul, h2]
    exact hx _ i
  have hsum : ‖(y : HardyVec ι)‖ ^ 2 ≤ (∑ i, C i ^ 2) * ‖szegoKernel z hz‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    gcongr with i
    rw [← mul_pow]
    gcongr
    exact lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg (hC i) (norm_nonneg _)) fun s => by
      simpa using hle i s
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_sq_szegoKernel, mul_one_div, le_div_iff₀ hpos] at hsum
  rwa [mul_pow, Real.sq_sqrt hpos.le, mul_comm]

/-- The ring `H^∞` is coherent: the relations between finitely many bounded holomorphic functions
form a finitely generated module. -/
private theorem fg_ker_linearCombination (f : ι → HInfinity) :
    (LinearMap.ker (Fintype.linearCombination HInfinity f)).FG := by
  refine fg_of_isometry (shiftRel f) evalRel_shiftRel norm_evalRel_le (fun x C hC => ?_)
    fun h hh => ?_
  · refine ⟨fun i => ofIsHInf _ (isHInf_evalRel fun z => hC z i), ?_, fun _ _ => rfl⟩
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    refine eq_zero_of_evalHom fun z hz => ?_
    simp only [smul_eq_mul, map_sum, map_mul, evalHom_ofIsHInf, mul_comm (evalRel f z _ x)]
    exact mem_relations.mp x.2 z hz
  · rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hh
    choose a ha using fun i => exists_hardyEval_eq (h i).2
    choose C hC0 hC using fun i => (h i).2.2
    refine ⟨⟨WithLp.toLp 2 a, mem_relations.mpr fun z _ => ?_⟩, fun z i => ha i z,
      √(∑ i, C i ^ 2), fun z _ => sqrt_mul_norm_le_of_sub_smul_eq hC0 (fun z i => ?_) z⟩
    · have hz := congr(evalHom z $hh)
      simp only [smul_eq_mul, map_sum, map_mul, map_zero] at hz
      rw [← hz]
      exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans congr($(ha i z) * evalHom z (f i))
    · exact (congr_arg norm (ha i z)).trans_le (hC i z)

end Relations

/-- If the relations between the members of each finite family in a commutative ring form a finitely
generated module, then the intersection of two finitely generated ideals is finitely generated. -/
private lemma inf_fg_of_fg_ker {R : Type*} [CommRing R]
    (hR : ∀ {ι : Type} [Fintype ι] (f : ι → R), (LinearMap.ker (Fintype.linearCombination R f)).FG)
    {I J : Ideal R} (hI : I.FG) (hJ : J.FG) : (I ⊓ J).FG := by
  obtain ⟨m, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  suffices h : Submodule.span R (Set.range f) ⊓ Submodule.span R (Set.range g) =
      (LinearMap.ker (Fintype.linearCombination R (Sum.elim f g))).map
        (Fintype.linearCombination R (Sum.elim f 0)) from h ▸ (hR _).map _
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_span_range_iff_exists_fun, Submodule.mem_map,
    LinearMap.mem_ker, Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    exact ⟨Sum.elim a (-b), by simp [-smul_eq_mul, ha, hb], by simpa using ha⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨_, rfl⟩, fun j => -c (.inr j), by simpa [add_eq_zero_iff_neg_eq'] using hc⟩

/--
**McVoy–Rubel theorem on finitely generated ideals of $H^\infty$.** For any two finitely
generated ideals $I$ and $J$ of the commutative ring $H^\infty$ of bounded holomorphic functions
on the open unit disc, the intersection $I \cap J$ is finitely generated. This answers Rubel's
Problem 5.24 positively.

Resolved by McVoy and Rubel (J. Funct. Anal. 21 (1976) 76-87), who proved that $H^\infty$ of the
unit disc is a coherent ring. Restated in Mortini, arXiv:1606.05568, and Hayman-Lingham
Update 5.24.

Source: R. Mortini,
Noncoherent uniform algebras in C^n (2016), arXiv:1606.05568.
Moved from `OpenConjectures/Analysis/RubelHInfinityCoherence`.
-/
public theorem RubelProblem524_holds : RubelProblem524 := fun _ _ hI hJ =>
  inf_fg_of_fg_ker fg_ker_linearCombination hI hJ

end MathlibExt.Analysis.RubelHInfinityCoherenceWanted
