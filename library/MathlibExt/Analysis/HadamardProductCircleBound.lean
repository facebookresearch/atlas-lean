/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.Polynomial
import MathlibExt.Analysis.Complex.HadamardProduct.ExponentialCoefficients
import MathlibExt.Analysis.Complex.HadamardProduct.CircleAverage

/-!
# Hadamard product circle bound

Apply the factorization estimate to normalized dilations and estimate
coefficient pairings by finite circle averages. Passing to the limit uses
only the finitely many coefficients in the product.
-/

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Analysis.HadamardProductCircleBoundWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-6028`), CC BY 4.0. -/

/-- **Normalized univalent functions with their Taylor coefficients.** An element of the class
$S$ is a function $f : \mathbb{C} \to \mathbb{C}$ together with a sequence $(a_m)_{m \ge 0}$ of
complex numbers such that $f$ is holomorphic and injective on the open unit disk $\mathbb{D}$ of
all $z \in \mathbb{C}$ with $|z| < 1$, $f(0) = 0$, $f'(0) = 1$, $a_0 = 0$, $a_1 = 1$, and for every
$z \in \mathbb{D}$ the series $\sum_{m \ge 0} a_m z^m$ is unconditionally summable with sum $f(z)$.

Source: [AMR-022-6028] Problem 6.28. -/
structure ClassS where
  f : ℂ → ℂ
  a : ℕ → ℂ
  holo : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)
  map_zero : f 0 = 0
  deriv_one : HasDerivAt f 1 0
  inj : Set.InjOn f (Metric.ball (0 : ℂ) 1)
  coeff_zero : a 0 = 0
  coeff_one : a 1 = 1
  taylor : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun m => a m * z ^ m) (f z)

/-- **Truncated Hadamard product with a polynomial.** For a sequence $(a_k)_{k \ge 0}$ of complex
numbers, a complex polynomial $P(z) = \sum_k p_k z^k$ and $n \in \mathbb{N}$, this is the
polynomial $\sum_{k=0}^{n} a_k p_k z^k$: the coefficient-wise (Hadamard) product of $P$ with the
power series $\sum_k a_k z^k$, truncated at degree $n$.

Source: [AMR-022-6028] Problem 6.28. -/
noncomputable def hadamardProduct (a : ℕ → ℂ) (P : Polynomial ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k * P.coeff k) * (Polynomial.X : Polynomial ℂ) ^ k

/-- **Sup norm of a polynomial on the unit circle.** For a complex polynomial $Q$, this is the
real number $\sup_{|z| = 1} |Q(z)|$, the supremum of $|Q(z)|$ over all $z \in \mathbb{C}$ with
$|z| = 1$.

Source: [AMR-022-6028] Problem 6.28. -/
noncomputable def circleMax (Q : Polynomial ℂ) : ℝ :=
  sSup ((fun z => ‖Q.eval z‖) '' Metric.sphere (0 : ℂ) 1)

/-- **Statement of the Hadamard product circle bound.** The proposition that for every
$n \in \mathbb{N}$, every function $f(z) = \sum_{m \ge 0} a_m z^m$ of the class $S$ of normalized
univalent functions on the unit disk, and every complex polynomial $P(z) = \sum_k p_k z^k$ of
degree at most $n$,
$$
\sup_{|z| = 1} \Bigl| \sum_{k=0}^{n} a_k p_k z^k \Bigr| \le n \sup_{|z| = 1} |P(z)|.
$$

Source: [AMR-022-6028] Problem 6.28, where it is posed as an open question. -/
def conjecture : Prop :=
  ∀ (n : ℕ) (S : ClassS) (P : Polynomial ℂ),
    P.natDegree ≤ n →
      circleMax (hadamardProduct S.a P n) ≤ (n : ℝ) * circleMax P

local notation "𝔻" => Metric.ball (0 : ℂ) 1

/-- Identify the given coefficients by `HasFPowerSeriesAt.eq_formalMultilinearSeries`. -/
private lemma series_coeff {a : ℕ → ℂ} {f : ℂ → ℂ}
    (h : ∀ z ∈ 𝔻, HasSum (fun k => a k * z ^ k) (f z)) :
    a = Complex.wimanTaylorCoefficient f := by
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    simpa [mul_comm] using h z hz
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt)

private lemma dilation_bound (S : ClassS) (n : ℕ) (p : ℕ → ℂ) {M : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k ∈ Finset.range (n + 1), p k * z ^ k‖ ≤ M)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ‖∑ k ∈ Finset.range (n + 1), (S.a k * (r : ℂ) ^ k / r) * p k‖ ≤ n * M := by
  let F := fun z : ℂ => S.f (r * z) / r
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hR : 1 < 1 / r := (lt_div_iff₀ hr.1).mpr (by simpa using hr.2)
  have hsub : Set.MapsTo (fun z : ℂ => (r : ℂ) * z) (Metric.ball 0 (1 / r)) 𝔻 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_comm]
    exact (lt_div_iff₀ hr.1).mp hz
  have hf : DifferentiableOn ℂ F (Metric.ball 0 (1 / r)) :=
    (S.holo.comp (by fun_prop) hsub).div_const _
  have hi : Set.InjOn F (Metric.ball 0 (1 / r)) := by
    intro z hz w hw h
    exact mul_left_cancel₀ hr' (S.inj (hsub hz) (hsub hw) ((div_left_inj₀ hr').mp h))
  have hz : F 0 = 0 := by simp [F, S.map_zero]
  have hd : HasDerivAt F 1 0 := by
    have h : HasDerivAt S.f 1 ((r : ℂ) * 0) := by simpa using S.deriv_one
    simpa [F, Function.comp_def, hr'] using
      (h.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ))).div_const (r : ℂ)
  obtain ⟨c, hm, hc⟩ := Complex.HadamardProduct.exists_factor hR hf hi hz hd
  have he : (fun k => S.a k * (r : ℂ) ^ k / r) = Complex.wimanTaylorCoefficient F := by
    refine series_coeff fun z h => ?_
    have ht := S.taylor _ (hsub (Metric.ball_subset_ball hR.le h))
    refine (ht.div_const (r : ℂ)).congr_fun fun k => ?_
    rw [mul_pow]
    ring
  rw [← he] at hc
  refine Complex.HadamardProduct.pairing_bound (a := fun k => S.a k * (r : ℂ) ^ k / r)
    (by simp [S.coeff_zero]) hc ?_ p hp
  cases n with
  | zero => simp
  | succ n => simpa using hm n

private lemma disk_bound (S : ClassS) (n : ℕ) (p : ℕ → ℂ) {M : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖∑ k ∈ Finset.range (n + 1), p k * z ^ k‖ ≤ M) :
    ‖∑ k ∈ Finset.range (n + 1), S.a k * p k‖ ≤ n * M := by
  have h : (1 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  let F (r : ℝ) := ‖∑ k ∈ Finset.range (n + 1), (S.a k * (r : ℂ) ^ k / r) * p k‖
  have hc : ContinuousAt F 1 := by unfold F; fun_prop (disch := norm_num)
  have hb : F 1 ≤ n * M := ContinuousWithinAt.closure_le h hc.continuousWithinAt
    continuousWithinAt_const fun _ hr => dilation_bound S n p hp hr
  simpa [F] using hb

/--
**Hadamard product circle bound for univalent functions.** For every $n \in \mathbb{N}$, every
function $f(z) = \sum_{m \ge 0} a_m z^m$ of the class $S$ of normalized univalent functions on the
unit disk, and every complex polynomial $P(z) = \sum_k p_k z^k$ of degree at most $n$,
$$
\sup_{|z| = 1} \Bigl| \sum_{k=0}^{n} a_k p_k z^k \Bigr| \le n \sup_{|z| = 1} |P(z)|.
$$

Robertson's conjecture implies the bound (Sheil-Small, J. Reine Angew. Math. 258 (1973)), and de
Branges (Acta Math. 154 (1985)) proved Milin's conjecture, hence Robertson's. Both facts are
recorded in Hayman-Lingham (arXiv:1809.07200, Problem 6.28, Update 6.1).

Source:
Walter K. Hayman and Eleanor F. Lingham, Research Problems in Function Theory (New Edition),
arXiv:1809.07200v2 (2018), https://arxiv.org/abs/1809.07200. Moved from
`OpenConjectures/Analysis/HadamardProductCircleBound`.
-/
theorem conjecture_holds : conjecture := by
  intro n S P hP
  have hcompact := (isCompact_sphere (0 : ℂ) 1).image P.continuous.norm
  have hone : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  refine csSup_le (Set.Nonempty.image _ ⟨1, hone⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : ‖z‖ = 1 := by simpa using hz
  let p (k : ℕ) := P.coeff k * z ^ k
  have hp (u : ℂ) (hu : ‖u‖ = 1) :
      ‖∑ k ∈ Finset.range (n + 1), p k * u ^ k‖ ≤ circleMax P := by
    have hzu : z * u ∈ Metric.sphere (0 : ℂ) 1 := by simp [hz', hu]
    have he := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) (z * u)
    have hle : ‖P.eval (z * u)‖ ≤ circleMax P :=
      le_csSup hcompact.bddAbove (Set.mem_image_of_mem _ hzu)
    simpa only [he, p, mul_pow, mul_assoc] using hle
  simpa only [hadamardProduct, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, p, mul_assoc] using
    disk_bound S n p hp

end MathlibExt.Analysis.HadamardProductCircleBoundWanted
