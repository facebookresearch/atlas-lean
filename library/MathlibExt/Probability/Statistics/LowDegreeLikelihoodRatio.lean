/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The low-degree likelihood ratio

A testing problem is a sequence of pairs of distributions $(\mathbb Q_n, \mathbb P_n)$ on
$\mathbb R^{N_n}$, the null and the planted distribution, with $\mathbb P_n \ll \mathbb Q_n$ and
likelihood ratio $L_n = d\mathbb P_n / d\mathbb Q_n$ in $L^2(\mathbb Q_n)$. The polynomials of
degree at most $D$ in the coordinates that are square-integrable under $\mathbb Q_n$ form a
finite-dimensional subspace $V_n^{\le D}$ of $L^2(\mathbb Q_n)$; the low-degree likelihood ratio
$L_n^{\le D}$ is the orthogonal projection of $L_n$ onto it, and the degree-$D$ advantage is its
norm $\|L_n^{\le D}\|$. Strong and weak detection are defined through tests, measurable sets of
rejected samples.

## Main definitions

* `MathlibExt.Probability.Statistics.TestingProblem`: testing problems.
* `TestingProblem.likelihoodRatio`: the likelihood ratio $L_n$ in $L^2(\mathbb Q_n)$.
* `lowDegreeSubspace`: the subspace $V_n^{\le D}$ of $L^2(\mathbb Q_n)$.
* `TestingProblem.lowDegreeLikelihoodRatio`: the low-degree likelihood ratio $L_n^{\le D}$.
* `TestingProblem.lowDegreeAdvantage`: the degree-$D$ advantage $\|L_n^{\le D}\|$.
* `StrongDetection`, `WeakDetection`: strong and weak detection.

## Main results

* `finiteDimensional_lowDegreeSubspace`: $V_n^{\le D}$ is finite-dimensional.
* `TestingProblem.lowDegreeAdvantage_eq_sqrt`: $\|L_n^{\le D}\| = \sqrt{\mathbb E_{\mathbb Q_n}
  [(L_n^{\le D})^2]}$.
* `TestingProblem.isGreatest_lowDegreeAdvantage`: the advantage is the largest ratio
  $\mathbb E_{\mathbb P_n}[f] / \sqrt{\mathbb E_{\mathbb Q_n}[f^2]}$ over $f \in V_n^{\le D}$
  with $\mathbb E_{\mathbb Q_n}[f^2] > 0$.

## Conventions

* $\mathbb R^N$ is `Fin N → ℝ`, and its polynomials are `MvPolynomial (Fin N) ℝ`.
* $V^{\le D}$ is `lowDegreeSubspace Q D`: the classes in $L^2$ that contain a polynomial of
  degree at most $D$.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- **Testing problem.** A testing problem is a sequence, indexed by $n \in \mathbb N$, of pairs of
probability distributions on $\mathbb R^{N_n}$: the null distribution $\mathbb Q_n$ (`null n`)
and the planted distribution $\mathbb P_n$ (`planted n`), where $N_n$ is `dim n`, such that
$\mathbb P_n$ is absolutely continuous with respect to $\mathbb Q_n$ and the likelihood ratio
$L_n = d\mathbb P_n / d\mathbb Q_n$ is square-integrable under $\mathbb Q_n$.

Source: as defined on the repository page
[Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md),
which credits D. Kunisky, A. S. Wein, A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio*, Mathematical Analysis, its
Applications and Computation, Springer (2022), arXiv:1907.11636, and S. B. Hopkins, *Statistical
Inference and the Sum of Squares Method*, PhD thesis, Cornell University (2018) (not read;
unverified). -/
structure TestingProblem where
  dim : ℕ → ℕ
  null : ∀ n, ProbabilityMeasure (Fin (dim n) → ℝ)
  planted : ∀ n, ProbabilityMeasure (Fin (dim n) → ℝ)
  absolutelyContinuous : ∀ n, (planted n : Measure (Fin (dim n) → ℝ)) ≪ null n
  memLp_rnDeriv : ∀ n,
    MemLp (fun y => ((planted n : Measure (Fin (dim n) → ℝ)).rnDeriv (null n) y).toReal) 2
      (null n : Measure (Fin (dim n) → ℝ))

attribute [nolint docBlame] TestingProblem.dim TestingProblem.null TestingProblem.planted
  TestingProblem.absolutelyContinuous TestingProblem.memLp_rnDeriv

namespace TestingProblem

/-- **Likelihood ratio of a testing problem.** For a testing problem and an index $n$, the
likelihood ratio $L_n = d\mathbb P_n / d\mathbb Q_n$, the Radon–Nikodym derivative of the planted
distribution $\mathbb P_n$ with respect to the null distribution $\mathbb Q_n$, as an element of
$L^2(\mathbb Q_n)$.

Source: as defined on the repository page
[Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md),
which credits D. Kunisky, A. S. Wein, A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio*, Mathematical Analysis, its
Applications and Computation, Springer (2022), arXiv:1907.11636, and S. B. Hopkins, *Statistical
Inference and the Sum of Squares Method*, PhD thesis, Cornell University (2018) (not read;
unverified). -/
noncomputable def likelihoodRatio (T : TestingProblem) (n : ℕ) :
    Lp ℝ 2 (T.null n : Measure (Fin (T.dim n) → ℝ)) :=
  (T.memLp_rnDeriv n).toLp _

end TestingProblem

/-- **Low-degree polynomial subspace.** Let $N \in \mathbb N$, let $\mathbb Q$ be a measure on
$\mathbb R^N$ and let $D \in \mathbb N$. The space $V^{\le D}$ is the set of elements of
$L^2(\mathbb Q)$ that agree $\mathbb Q$-almost everywhere with a polynomial of degree at most $D$
in the coordinates of $Y \in \mathbb R^N$: the polynomials of degree at most $D$ that are
square-integrable under $\mathbb Q$, identified when they agree $\mathbb Q$-almost everywhere. It
is a subspace of $L^2(\mathbb Q)$, whose inner product is
$\langle f, g\rangle = \mathbb E_{\mathbb Q}[fg]$. The definition does not require $\mathbb Q$ to
be a probability measure.

For a probability distribution $\mathbb Q$, this is the space credited below; the extension to all
measures is introduced here.

Source: as defined on the repository page
[Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md),
which credits D. Kunisky, A. S. Wein, A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio*, Mathematical Analysis, its
Applications and Computation, Springer (2022), arXiv:1907.11636 (Definition 1.14) (not read;
unverified). -/
def lowDegreeSubspace {N : ℕ} (Q : Measure (Fin N → ℝ)) (D : ℕ) : Submodule ℝ (Lp ℝ 2 Q) where
  carrier := {f | ∃ p : MvPolynomial (Fin N) ℝ, p.totalDegree ≤ D ∧
    f =ᵐ[Q] fun y => MvPolynomial.eval y p}
  add_mem' := by
    rintro f g ⟨p, hp, hf⟩ ⟨q, hq, hg⟩
    refine ⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le hp hq), ?_⟩
    filter_upwards [Lp.coeFn_add f g, hf, hg] with y h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃, map_add]
  zero_mem' := ⟨0, by simp, by
    filter_upwards [Lp.coeFn_zero ℝ 2 Q] with y hy
    rw [hy, Pi.zero_apply, map_zero]⟩
  smul_mem' := by
    rintro c f ⟨p, hp, hf⟩
    refine ⟨c • p, (MvPolynomial.totalDegree_smul_le c p).trans hp, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hf] with y h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, MvPolynomial.smul_eval, smul_eq_mul]

/-- **The low-degree subspace is finite-dimensional.** Let $N \in \mathbb N$, let $\mathbb Q$ be a
measure on $\mathbb R^N$ and let $D \in \mathbb N$. The space $V^{\le D}$ of the elements of
$L^2(\mathbb Q)$ that agree $\mathbb Q$-almost everywhere with a polynomial of degree at most $D$
in the coordinates is a finite-dimensional real vector space.

Source: derived here. -/
theorem finiteDimensional_lowDegreeSubspace {N : ℕ} (Q : Measure (Fin N → ℝ)) (D : ℕ) :
    FiniteDimensional ℝ (lowDegreeSubspace Q D) := by
  -- The square-integrable polynomials of degree at most `D` map linearly onto the subspace.
  let W : Submodule ℝ (MvPolynomial (Fin N) ℝ) :=
    { carrier := {p | p.totalDegree ≤ D ∧ MemLp (fun y => MvPolynomial.eval y p) 2 Q}
      add_mem' := by
        rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
        refine ⟨(MvPolynomial.totalDegree_add p q).trans (max_le hp hq), ?_⟩
        exact (hp'.add hq').ae_eq (Eventually.of_forall fun y => by simp)
      zero_mem' := ⟨by simp, MemLp.zero.ae_eq (Eventually.of_forall fun y => by simp)⟩
      smul_mem' := by
        rintro c p ⟨hp, hp'⟩
        refine ⟨(MvPolynomial.totalDegree_smul_le c p).trans hp, ?_⟩
        exact (hp'.const_mul c).ae_eq
          (Eventually.of_forall fun y => by simp [MvPolynomial.smul_eval]) }
  have hW : W ≤ MvPolynomial.restrictTotalDegree (Fin N) ℝ D := fun p hp =>
    (MvPolynomial.mem_restrictTotalDegree (Fin N) D p).2 hp.1
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hW
  let φ : W →ₗ[ℝ] Lp ℝ 2 Q :=
    { toFun := fun p => p.2.2.toLp _
      map_add' := fun p q => by
        rw [← MemLp.toLp_add]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 (Eventually.of_forall fun y => map_add _ _ _)
      map_smul' := fun c p => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact (MemLp.toLp_eq_toLp_iff _ _).2
          (Eventually.of_forall fun y => MvPolynomial.smul_eval y p.1 c) }
  have hrange : LinearMap.range φ = lowDegreeSubspace Q D := by
    ext f
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, p.2.1, MemLp.coeFn_toLp p.2.2⟩
    · rintro ⟨p, hp, hf⟩
      have hmem : MemLp (fun y => MvPolynomial.eval y p) 2 Q := (Lp.memLp f).ae_eq hf
      exact ⟨⟨p, hp, hmem⟩, by
        change hmem.toLp _ = f
        rw [← Lp.toLp_coeFn f (Lp.memLp f)]
        exact (MemLp.toLp_eq_toLp_iff _ _).2 hf.symm⟩
  rw [← hrange]
  infer_instance

instance instFiniteDimensionalLowDegreeSubspace {N : ℕ} (Q : Measure (Fin N → ℝ)) (D : ℕ) :
    FiniteDimensional ℝ (lowDegreeSubspace Q D) :=
  finiteDimensional_lowDegreeSubspace Q D

namespace TestingProblem

/-- **Low-degree likelihood ratio.** For a testing problem, an index $n$ and a degree
$D \in \mathbb N$, the low-degree likelihood ratio $L_n^{\le D}$ is the orthogonal projection, in
$L^2(\mathbb Q_n)$, of the likelihood ratio $L_n = d\mathbb P_n / d\mathbb Q_n$ onto the
finite-dimensional subspace $V_n^{\le D}$ of the polynomials of degree at most $D$ in the
coordinates that are square-integrable under $\mathbb Q_n$.

Source: as defined on the repository page
[Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md),
which credits D. Kunisky, A. S. Wein, A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio*, Mathematical Analysis, its
Applications and Computation, Springer (2022), arXiv:1907.11636, and S. B. Hopkins, *Statistical
Inference and the Sum of Squares Method*, PhD thesis, Cornell University (2018) (not read;
unverified). -/
noncomputable def lowDegreeLikelihoodRatio (T : TestingProblem) (n D : ℕ) :
    Lp ℝ 2 (T.null n : Measure (Fin (T.dim n) → ℝ)) :=
  (lowDegreeSubspace (T.null n : Measure (Fin (T.dim n) → ℝ)) D).starProjection
    (T.likelihoodRatio n)

/-- **Low-degree advantage.** For a testing problem, an index $n$ and a degree $D \in \mathbb N$,
the degree-$D$ advantage is the norm $\|L_n^{\le D}\|$ in $L^2(\mathbb Q_n)$ of the low-degree
likelihood ratio $L_n^{\le D}$.

Source: as defined on the repository page
[Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md),
which credits D. Kunisky, A. S. Wein, A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio*, Mathematical Analysis, its
Applications and Computation, Springer (2022), arXiv:1907.11636, and S. B. Hopkins, *Statistical
Inference and the Sum of Squares Method*, PhD thesis, Cornell University (2018) (not read;
unverified). -/
noncomputable def lowDegreeAdvantage (T : TestingProblem) (n D : ℕ) : ℝ :=
  ‖T.lowDegreeLikelihoodRatio n D‖

/-- **The advantage as a root mean square.** For a testing problem, an index $n$ and a degree
$D \in \mathbb N$, the degree-$D$ advantage is
$\|L_n^{\le D}\| = \sqrt{\mathbb E_{\mathbb Q_n}[(L_n^{\le D})^2]}$.

Source: a special case of Mathlib's `norm_eq_sqrt_real_inner`. -/
theorem lowDegreeAdvantage_eq_sqrt (T : TestingProblem) (n D : ℕ) :
    T.lowDegreeAdvantage n D = √(∫ y, T.lowDegreeLikelihoodRatio n D y ^ 2
      ∂(T.null n : Measure (Fin (T.dim n) → ℝ))) := by
  simpa only [lowDegreeAdvantage, L2.inner_def, Real.inner_apply, sq] using
    norm_eq_sqrt_real_inner (T.lowDegreeLikelihoodRatio n D)

/-- **The advantage as a best normalized mean.** For a testing problem, an index $n$ and a degree
$D \in \mathbb N$, the degree-$D$ advantage $\|L_n^{\le D}\|$ is the largest value of
$\mathbb E_{\mathbb P_n}[f] / \sqrt{\mathbb E_{\mathbb Q_n}[f^2]}$ over the elements $f$ of
$V_n^{\le D}$ with $\mathbb E_{\mathbb Q_n}[f^2] > 0$:

$$\|L_n^{\le D}\| = \max_{f \in V_n^{\le D},\ \mathbb E_{\mathbb Q_n}[f^2] > 0}
\frac{\mathbb E_{\mathbb P_n}[f]}{\sqrt{\mathbb E_{\mathbb Q_n}[f^2]}},$$

and the maximum is attained.

Source: Derived here from the [Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md). -/
theorem isGreatest_lowDegreeAdvantage (T : TestingProblem) (n D : ℕ) :
    IsGreatest {r : ℝ | ∃ f ∈ lowDegreeSubspace (T.null n : Measure (Fin (T.dim n) → ℝ)) D,
      0 < ∫ y, f y ^ 2 ∂(T.null n : Measure (Fin (T.dim n) → ℝ)) ∧
      r = (∫ y, f y ∂(T.planted n : Measure (Fin (T.dim n) → ℝ))) /
        √(∫ y, f y ^ 2 ∂(T.null n : Measure (Fin (T.dim n) → ℝ)))}
      (T.lowDegreeAdvantage n D) := by
  set Q : Measure (Fin (T.dim n) → ℝ) := (T.null n : Measure (Fin (T.dim n) → ℝ)) with hQ
  set V := lowDegreeSubspace Q D with hV
  set L₀ := T.lowDegreeLikelihoodRatio n D with hL₀
  -- In `L²(ℚₙ)`, the squared norm is the integral of the square.
  have hsq : ∀ f : Lp ℝ 2 Q, ‖f‖ ^ 2 = ∫ y, f y ^ 2 ∂Q := fun f => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp [sq])
  have hroot : ∀ f : Lp ℝ 2 Q, √(∫ y, f y ^ 2 ∂Q) = ‖f‖ := fun f => by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  -- The planted mean of an element of `L²(ℚₙ)` is its inner product with the likelihood ratio,
  -- and on `V` it is the inner product with the projection `L₀`.
  have hplanted : ∀ f : Lp ℝ 2 Q,
      ∫ y, f y ∂(T.planted n : Measure (Fin (T.dim n) → ℝ)) = ⟪T.likelihoodRatio n, f⟫_ℝ := by
    intro f
    rw [L2.inner_def, ← integral_toReal_rnDeriv_mul (T.absolutelyContinuous n)]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (T.memLp_rnDeriv n)] with y hy
    rw [likelihoodRatio, hy]
    simp [mul_comm]
  have hmean : ∀ f ∈ V, ∫ y, f y ∂(T.planted n : Measure (Fin (T.dim n) → ℝ)) = ⟪L₀, f⟫_ℝ := by
    intro f hf
    rw [hplanted, hL₀, lowDegreeLikelihoodRatio, Submodule.inner_starProjection_left_eq_right,
      (Submodule.starProjection_eq_self_iff).2 hf]
  have hL₀V : L₀ ∈ V := Submodule.starProjection_apply_mem V _
  -- `L₀` is nonzero: the constant `1` lies in `V`, and `⟪L₀, 1⟫ = 𝔼_ℙ[1] = 1`.
  have hone : ⇑(Lp.const 2 Q (1 : ℝ)) =ᵐ[Q] fun _ => (1 : ℝ) := Lp.coeFn_const 2 Q 1
  have hone_mem : Lp.const 2 Q (1 : ℝ) ∈ V := ⟨1, by simp, by
    filter_upwards [hone] with y hy
    rw [hy, map_one]⟩
  have hL₀one : ⟪L₀, Lp.const 2 Q (1 : ℝ)⟫_ℝ = 1 := by
    rw [← hmean _ hone_mem, integral_congr_ae ((T.absolutelyContinuous n).ae_eq hone)]
    simp
  have hpos : 0 < ‖L₀‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h, inner_zero_left] at hL₀one
    exact zero_ne_one hL₀one
  refine ⟨⟨L₀, hL₀V, ?_, ?_⟩, ?_⟩
  · rw [← hsq]
    exact pow_pos hpos 2
  · rw [hmean _ hL₀V, hroot, real_inner_self_eq_norm_sq, lowDegreeAdvantage, ← hL₀, sq,
      mul_div_assoc, div_self hpos.ne', mul_one]
  · rintro r ⟨f, hf, hf0, rfl⟩
    rw [hmean f hf, hroot]
    have hfpos : 0 < ‖f‖ := by
      rw [← hsq] at hf0
      exact (norm_nonneg f).lt_of_ne' fun h => by rw [h] at hf0; norm_num at hf0
    rw [div_le_iff₀ hfpos, lowDegreeAdvantage, ← hL₀]
    exact real_inner_le_norm L₀ f

end TestingProblem

/-- **Strong detection.** Let $(N_n)$ be a sequence of natural numbers and let $\mathbb Q_n$ (the
null) and $\mathbb P_n$ (the planted distribution) be probability distributions on
$\mathbb R^{N_n}$. A test is a sequence of measurable sets $R_n \subseteq \mathbb R^{N_n}$, the
samples it rejects. Strong detection holds if some test has
$\mathbb Q_n(\text{reject}) + \mathbb P_n(\text{accept}) = \mathbb Q_n(R_n) +
\mathbb P_n(\mathbb R^{N_n} \setminus R_n) \to 0$ as $n \to \infty$. The definition does not
require $\mathbb P_n \ll \mathbb Q_n$ or a square-integrable likelihood ratio.

The encoding of a test as a sequence of measurable sets of rejected samples is introduced here.

For the null and planted distributions of a testing problem, this is the notion credited below;
dropping $\mathbb P_n \ll \mathbb Q_n$ and the condition $L_n \in L^2(\mathbb Q_n)$ is
introduced here.

Source: as defined on the repository page
[Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md),
which credits D. Kunisky, A. S. Wein, A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio*, Mathematical Analysis, its
Applications and Computation, Springer (2022), arXiv:1907.11636, and S. B. Hopkins, *Statistical
Inference and the Sum of Squares Method*, PhD thesis, Cornell University (2018) (not read;
unverified). -/
def StrongDetection {N : ℕ → ℕ} (Q P : ∀ n, ProbabilityMeasure (Fin (N n) → ℝ)) : Prop :=
  ∃ R : ∀ n, Set (Fin (N n) → ℝ), (∀ n, MeasurableSet (R n)) ∧
    Tendsto (fun n => Q n (R n) + P n (R n)ᶜ) atTop (𝓝 0)

/-- **Weak detection.** Let $(N_n)$ be a sequence of natural numbers and let $\mathbb Q_n$ (the
null) and $\mathbb P_n$ (the planted distribution) be probability distributions on
$\mathbb R^{N_n}$. A test is a sequence of measurable sets $R_n \subseteq \mathbb R^{N_n}$, the
samples it rejects. Weak detection holds if some test has
$\mathbb Q_n(\text{reject}) + \mathbb P_n(\text{accept}) \le 1 - \Omega(1)$: there is
$\varepsilon > 0$ with $\mathbb Q_n(R_n) + \mathbb P_n(\mathbb R^{N_n} \setminus R_n) \le
1 - \varepsilon$ for all large $n$. The definition does not require $\mathbb P_n \ll \mathbb Q_n$
or a square-integrable likelihood ratio.

The encoding of a test as a sequence of measurable sets of rejected samples is introduced here.

For the null and planted distributions of a testing problem, this is the notion credited below;
dropping $\mathbb P_n \ll \mathbb Q_n$ and the condition $L_n \in L^2(\mathbb Q_n)$ is
introduced here.

Source: as defined on the repository page
[Low-degree likelihood ratio and low-degree advantage](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Probability/statistical-estimation/minimax-lower-bounds/low-degree-likelihood-ratio-method/low-degree-likelihood-ratio.md),
which credits D. Kunisky, A. S. Wein, A. S. Bandeira, *Notes on Computational Hardness of
Hypothesis Testing: Predictions Using the Low-Degree Likelihood Ratio*, Mathematical Analysis, its
Applications and Computation, Springer (2022), arXiv:1907.11636, and S. B. Hopkins, *Statistical
Inference and the Sum of Squares Method*, PhD thesis, Cornell University (2018) (not read;
unverified). -/
def WeakDetection {N : ℕ → ℕ} (Q P : ∀ n, ProbabilityMeasure (Fin (N n) → ℝ)) : Prop :=
  ∃ R : ∀ n, Set (Fin (N n) → ℝ), (∀ n, MeasurableSet (R n)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ((Q n (R n) : ℝ) + P n (R n)ᶜ) ≤ 1 - ε

end MathlibExt.Probability.Statistics
