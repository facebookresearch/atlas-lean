/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp

/-!
# Sign-pattern and Lotka–Volterra inference from steady-state samples

Abundances $x \in \mathbb R^N_{\ge 0}$ of $N$ taxa follow $\dot x_i = x_i f_i(x)$, with every rate
$f_i$ continuously differentiable on all of $\mathbb R^N$. A steady-state sample $x$ with taxon $i$
present has $f_i(x) = 0$. If the sign pattern $s$ of the Jacobian
$J_{ij} = \partial f_i / \partial x_j$ is constant on $\mathbb R^N_{\ge 0}$, then for two samples
$x, x'$ containing taxon $i$ the mean of the $i$-th Jacobian row along the segment from $x$ to $x'$
has the sign pattern $s_i$ and is orthogonal to $x' - x$, and $s_i$ lies in the intersection
$\hat S_i$ of the sets $S(x' - x)$ of sign patterns of vectors orthogonal to $x' - x$. For the
generalized Lotka–Volterra rates $f_i(x) = r_i + \sum_j a_{ij} x_j$, every sample containing taxon
$i$ satisfies the linear equation $r_i + \sum_j a_{ij} x_j = 0$. If the augmented row
$(a_{i1}, \dots, a_{iN}, r_i)$ is not zero and $N$ affinely independent samples contain taxon $i$,
this equation describes a hyperplane through them and determines the augmented row up to a common
factor.

## Main definitions

* `IsSteadyState f x`: $x$ is an equilibrium of $\dot x_i = x_i f_i(x)$.
* `jacobian f x`: the Jacobian $J_{ij}(x) = \partial f_i / \partial x_j$ of the per-capita rates.
* `segmentMeanRow f i x x'`: the mean of the $i$-th Jacobian row along the segment from $x$ to
  $x'$.
* `orthogonalSignPatterns d`: the sign patterns of the vectors orthogonal to $d$.
* `admissibleSignPatterns X i`: the sign patterns in $S(x' - x)$ for all samples $x, x' \in X$
  containing taxon $i$.
* `carryingCapacity r A i`: the ratio $K_i = -r_i / a_{ii}$ of the Lotka–Volterra model, read as
  the abundance of taxon $i$ in a monoculture only when it is positive.

## Main results

* `orthogonality_constraint`, `sign_mem_admissibleSignPatterns`: the orthogonality constraint and
  $s_i \in \hat S_i$.
* `mem_orthogonalSignPatterns_iff`: $S(d)$ consists of the sign patterns of the orthant faces met
  by the subspace $\{y : y \cdot d = 0\}$, which is a hyperplane when $d \ne 0$ and all of
  $\mathbb R^N$ when $d = 0$.
* `neg_mem_admissibleSignPatterns`, `eq_of_mem_admissibleSignPatterns`: $\hat S_i$ contains
  $-s_i$, $0$ and $s_i$, and if $\hat S_i \subseteq \{-a, 0, a\}$ the sign of one nonzero entry of
  $s_i$ fixes $s_i$.
* `glv_steady_state_equation`: the Lotka–Volterra samples containing taxon $i$ satisfy the linear
  equation $r_i + \sum_j a_{ij} x_j = 0$.
* `glv_row_unique_up_to_scale`: if $(a_{i1}, \dots, a_{iN}, r_i) \ne 0$, $N$ affinely independent
  samples containing taxon $i$ determine it up to scale, and one known nonzero entry fixes the
  scale.
* `contDiff_glvRates`: the Lotka–Volterra rates are continuously differentiable.
* `carryingCapacity_smul`: the carrying capacity is unchanged by that scale.

## Implementation notes

The definitions are not exposed. `isSteadyState_iff`, `jacobian_apply`, `segmentMeanRow_apply`,
`mem_orthogonalSignPatterns`, `mem_admissibleSignPatterns_iff`, `glvRates_apply` and
`carryingCapacity_eq` unfold them for importing modules.

## References

* [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
  ecological networks of microbial communities* (Results, Eqs. (1)–(2); Methods, Eqs. (3)–(5);
  Supplementary Notes 1 and 5)][xiao2017mapping].
-/

public section

open Finset MeasureTheory intervalIntegral

namespace Domains.Biology.Ecology.SteadyStateSignInference

variable {ι : Type*} [Fintype ι]

/-! ### The model and its steady states -/

/-- **Steady state.** For per-capita growth rates $f_i : \mathbb R^N \to \mathbb R$ of $N$ taxa, a
state $x$ is a steady state of $\dot x_i = x_i f_i(x)$ when $x_i f_i(x) = 0$ for every $i$, that is,
when $f_i(x) = 0$ for every taxon $i$ present in $x$ ($x_i \ne 0$).

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities*
(Results, "Theoretical basis", Eq. (1))][xiao2017mapping], which takes the nontrivial steady
states $x \ne 0$ as samples. -/
def IsSteadyState (f : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : Prop :=
  ∀ i, x i * f i x = 0

omit [Fintype ι] in
-- Unfolds `IsSteadyState`.
theorem isSteadyState_iff {f : ι → (ι → ℝ) → ℝ} {x : ι → ℝ} :
    IsSteadyState f x ↔ ∀ i, x i * f i x = 0 :=
  Iff.rfl

-- Main's `MetaMathlibExt.jacobianMatrix` (MathlibExt/Analysis/Calculus/Jacobian) is indexed by
-- `Fin`; this one takes any finite index type and agrees with it where `f` is differentiable.
/-- **Jacobian of the per-capita rates.** For per-capita growth rates
$f_i : \mathbb R^N \to \mathbb R$ and a state $x$, the matrix
$J_{ij}(x) = \partial f_i(x) / \partial x_j$, the derivative of $f_i$ at $x$ in the direction of the
$j$-th coordinate vector ($0$ where $f_i$ is not differentiable).

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Results, "Theoretical basis")][xiao2017mapping]. -/
noncomputable def jacobian [DecidableEq ι] (f : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  fun i j => fderiv ℝ (f i) x (Pi.single j 1)

omit [Fintype ι] in
-- Unfolds `jacobian`.
theorem jacobian_apply [DecidableEq ι] (f : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) (i j : ι) :
    jacobian f x i j = fderiv ℝ (f i) x (Pi.single j 1) := by
  rw [jacobian]

/-- **Mean Jacobian row along a segment.** For per-capita growth rates $f$, a taxon $i$ and states
$x, x'$, the vector
$y_j = \int_0^1 J_{ij}\bigl(x + \sigma (x' - x)\bigr)\, d\sigma$, the mean along the segment
from $x$ to $x'$ of the $i$-th row of the Jacobian $J_{ij} = \partial f_i / \partial x_j$ ($0$ where
$f_i$ is not differentiable). The integral is $0$ when its integrand is not integrable on $[0, 1]$,
by the convention of Mathlib's interval integral.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Methods, Eq. (4))][xiao2017mapping]. -/
noncomputable def segmentMeanRow [DecidableEq ι] (f : ι → (ι → ℝ) → ℝ) (i : ι) (x x' : ι → ℝ) :
    ι → ℝ :=
  fun j => ∫ σ in (0 : ℝ)..1, jacobian f (x + σ • (x' - x)) i j

omit [Fintype ι] in
-- Unfolds `segmentMeanRow`.
theorem segmentMeanRow_apply [DecidableEq ι] (f : ι → (ι → ℝ) → ℝ) (i : ι) (x x' : ι → ℝ) (j : ι) :
    segmentMeanRow f i x x' j = ∫ σ in (0 : ℝ)..1, jacobian f (x + σ • (x' - x)) i j := by
  rw [segmentMeanRow]

/-- **Sign patterns orthogonal to a vector.** For $d \in \mathbb R^N$, the set $S(d)$ of sign
patterns $s \in \{-, 0, +\}^N$ of the vectors $y$ with $y \cdot d = 0$.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Supplementary Note 1, Theorem 2)][xiao2017mapping],
where $d = x^I - x^K$ for two samples. -/
def orthogonalSignPatterns (d : ι → ℝ) : Set (ι → SignType) :=
  {s | ∃ y : ι → ℝ, (∀ j, SignType.sign (y j) = s j) ∧ ∑ j, y j * d j = 0}

-- Unfolds `orthogonalSignPatterns`.
theorem mem_orthogonalSignPatterns {d : ι → ℝ} {s : ι → SignType} :
    s ∈ orthogonalSignPatterns d ↔
      ∃ y : ι → ℝ, (∀ j, SignType.sign (y j) = s j) ∧ ∑ j, y j * d j = 0 :=
  Iff.rfl

/-- **Admissible sign patterns.** For a set $X$ of samples and a taxon $i$, the set $\hat S_i$ of
sign patterns that lie in $S(x' - x)$ for all $x, x' \in X$ in which taxon $i$ is present
($0 < x_i$, $0 < x'_i$), where $S(d)$ is the set of sign patterns of the vectors orthogonal to
$d$.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities*
(Supplementary Note 1, Theorem 2)][xiao2017mapping]. -/
def admissibleSignPatterns (X : Set (ι → ℝ)) (i : ι) : Set (ι → SignType) :=
  {s | ∀ x ∈ X, ∀ x' ∈ X, 0 < x i → 0 < x' i → s ∈ orthogonalSignPatterns (x' - x)}

-- Unfolds `admissibleSignPatterns`.
theorem mem_admissibleSignPatterns_iff {X : Set (ι → ℝ)} {i : ι} {s : ι → SignType} :
    s ∈ admissibleSignPatterns X i ↔
      ∀ x ∈ X, ∀ x' ∈ X, 0 < x i → 0 < x' i → s ∈ orthogonalSignPatterns (x' - x) :=
  Iff.rfl

/-! ### The orthogonality constraint -/

/-- **Orthogonality constraint.** Let the per-capita growth rates $f_1, \dots, f_N$ of
$\dot x_i = x_i f_i(x)$ be continuously differentiable on $\mathbb R^N$, with Jacobian
$J_{ij} = \partial f_i / \partial x_j$, and let its sign pattern be constant on
$\mathbb R^N_{\ge 0}$: $\operatorname{sign} J_{ij}(x) = s_{ij}$ for all $x \ge 0$. For states
$x, x' \ge 0$ and a taxon $i$, the mean
$y_j = \int_0^1 J_{ij}\bigl(x + \sigma (x' - x)\bigr)\, d\sigma$ of the $i$-th Jacobian row along
the segment from $x$ to $x'$ satisfies $f_i(x') - f_i(x) = y \cdot (x' - x)$, and
$\operatorname{sign} y_j = s_{ij}$ for every $j$.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Methods, Eqs. (3)–(5); Supplementary Note 1,
Eq. (S2) and Remark 4)][xiao2017mapping], which take the $f_i$ meromorphic; the proof is derived
here. -/
theorem orthogonality_constraint [DecidableEq ι] {f : ι → (ι → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {s : Matrix ι ι SignType}
    (hs : ∀ x : ι → ℝ, 0 ≤ x → ∀ i j, SignType.sign (jacobian f x i j) = s i j)
    {x x' : ι → ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (i : ι) :
    f i x' - f i x = ∑ j, segmentMeanRow f i x x' j * (x' j - x j) ∧
      ∀ j, SignType.sign (segmentMeanRow f i x x' j) = s i j := by
  have hcont : Continuous fun σ : ℝ => fderiv ℝ (f i) (x + σ • (x' - x)) :=
    ((hf i).continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hentry (j : ι) : Continuous fun σ : ℝ => jacobian f (x + σ • (x' - x)) i j :=
    (continuous_clm_apply.1 hcont) _
  have hmem : ∀ σ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ x + σ • (x' - x) := by
    intro σ hσ j
    have h : (x + σ • (x' - x)) j = (1 - σ) * x j + σ * x' j := by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [Pi.zero_apply, h]
    have h1 : 0 ≤ x j := hx j
    have h2 : 0 ≤ x' j := hx' j
    exact add_nonneg (mul_nonneg (by linarith [hσ.2]) h1) (mul_nonneg hσ.1 h2)
  refine ⟨?_, fun j => ?_⟩
  · -- the fundamental theorem of calculus along the segment
    have hderiv : ∀ σ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ => f i (x + τ • (x' - x)))
        (∑ j, jacobian f (x + σ • (x' - x)) i j * (x' j - x j)) σ := by
      intro σ _
      have h0 : HasDerivAt (fun τ : ℝ => τ • (x' - x)) (x' - x) σ := by
        simpa using (hasDerivAt_id σ).smul_const (x' - x)
      have h1 : HasDerivAt (fun τ : ℝ => x + τ • (x' - x)) (x' - x) σ :=
        (hasDerivAt_const_add_iff x).2 h0
      have h2 : HasDerivAt (fun τ => f i (x + τ • (x' - x)))
          (fderiv ℝ (f i) (x + σ • (x' - x)) (x' - x)) σ :=
        ((hf i).differentiable one_ne_zero (x + σ • (x' - x))).hasFDerivAt.comp_hasDerivAt σ h1
      -- the derivative in the direction `x' - x` is the sum of the partial derivatives
      have hsum := (fderiv ℝ (f i) (x + σ • (x' - x))).toLinearMap.pi_apply_eq_sum_univ (x' - x)
      have hsingle : ∀ j : ι, (fun k => if j = k then (1 : ℝ) else 0) = Pi.single j 1 := fun j => by
        funext k
        simp [Pi.single_apply, eq_comm]
      simp only [ContinuousLinearMap.coe_coe, smul_eq_mul, hsingle] at hsum
      rw [hsum] at h2
      convert h2 using 1
      exact Finset.sum_congr rfl fun j _ => by rw [jacobian, mul_comm, Pi.sub_apply]
    have hint : IntervalIntegrable
        (fun σ => ∑ j, jacobian f (x + σ • (x' - x)) i j * (x' j - x j)) volume 0 1 :=
      (continuous_finsetSum _ fun j _ => (hentry j).mul continuous_const).intervalIntegrable _ _
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
    rw [← hftc, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_mul_const]
      rfl
    · intro j _
      exact ((hentry j).mul continuous_const).intervalIntegrable _ _
  · -- the sign of the mean is the constant sign of the entry
    have hsgn : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
        SignType.sign (jacobian f (x + σ • (x' - x)) i j) = s i j :=
      fun σ hσ => hs _ (hmem σ hσ) i j
    have hII := (hentry j).intervalIntegrable (μ := volume) 0 1
    rcases h : s i j with _ | _ | _
    · -- zero
      have hz : ∀ σ ∈ Set.uIcc (0 : ℝ) 1, jacobian f (x + σ • (x' - x)) i j = 0 := by
        intro σ hσ
        rw [Set.uIcc_of_le zero_le_one] at hσ
        exact sign_eq_zero_iff.1 ((hsgn σ hσ).trans h)
      simp only [segmentMeanRow]
      rw [integral_congr hz, intervalIntegral.integral_zero, sign_zero]
      rfl
    · -- negative
      have hneg : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < -jacobian f (x + σ • (x' - x)) i j := fun σ hσ =>
        neg_pos.2 (sign_eq_neg_one_iff.1 ((hsgn σ (Set.Ioo_subset_Icc_self hσ)).trans h))
      have := intervalIntegral_pos_of_pos_on hII.neg hneg zero_lt_one
      simp only [Pi.neg_apply, intervalIntegral.integral_neg] at this
      exact sign_neg (neg_pos.1 this)
    · -- positive
      have hpos : ∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < jacobian f (x + σ • (x' - x)) i j := fun σ hσ =>
        sign_eq_one_iff.1 ((hsgn σ (Set.Ioo_subset_Icc_self hσ)).trans h)
      exact sign_pos (intervalIntegral_pos_of_pos_on hII hpos zero_lt_one)

/-- **The sign pattern is admissible.** Let the per-capita growth rates $f_1, \dots, f_N$ of
$\dot x_i = x_i f_i(x)$ be continuously differentiable on $\mathbb R^N$, with Jacobian
$J_{ij} = \partial f_i / \partial x_j$ of constant sign pattern on $\mathbb R^N_{\ge 0}$:
$\operatorname{sign} J_{ij}(x) = s_{ij}$ for all $x \ge 0$. Let $X$ be a set of steady states
($x_i f_i(x) = 0$ for all $i$) in $\mathbb R^N_{\ge 0}$. Then for every taxon $i$ and all
$x, x' \in X$ in which taxon $i$ is present ($x_i > 0$, $x'_i > 0$), the pattern
$s_i = (s_{i1}, \dots, s_{iN})$ is the sign pattern of some vector orthogonal to $x' - x$; that
is, $s_i$ lies in the intersection $\hat S_i$ of the sets $S(x' - x)$.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Supplementary Note 1, Theorem 2)][xiao2017mapping],
which takes the $f_i$ meromorphic; the proof is derived here. -/
theorem sign_mem_admissibleSignPatterns [DecidableEq ι] {f : ι → (ι → ℝ) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) {s : Matrix ι ι SignType}
    (hs : ∀ x : ι → ℝ, 0 ≤ x → ∀ i j, SignType.sign (jacobian f x i j) = s i j)
    {X : Set (ι → ℝ)} (hX : ∀ x ∈ X, 0 ≤ x ∧ IsSteadyState f x) (i : ι) :
    s i ∈ admissibleSignPatterns X i := by
  intro x hxX x' hx'X hxi hx'i
  obtain ⟨hxo, hxs⟩ := hX x hxX
  obtain ⟨hx'o, hx's⟩ := hX x' hx'X
  obtain ⟨hdiff, hsign⟩ := orthogonality_constraint hf hs hxo hx'o i
  have h0 : f i x = 0 := (mul_eq_zero.1 (hxs i)).resolve_left hxi.ne'
  have h0' : f i x' = 0 := (mul_eq_zero.1 (hx's i)).resolve_left hx'i.ne'
  refine ⟨segmentMeanRow f i x x', hsign, ?_⟩
  simpa [h0, h0'] using hdiff.symm

/-! ### The admissible sign patterns -/

/-- **The zero pattern is always orthogonal.** For every $d \in \mathbb R^N$, the zero pattern lies
in the set $S(d)$ of sign patterns of the vectors orthogonal to $d$.

Source: derived here. -/
theorem zero_mem_orthogonalSignPatterns (d : ι → ℝ) : 0 ∈ orthogonalSignPatterns d :=
  ⟨0, fun _ => by simp, by simp⟩

/-- **Orthogonal sign patterns come in pairs.** For $d \in \mathbb R^N$, the set $S(d)$ of sign
patterns of the vectors orthogonal to $d$ is closed under negation.

Source: derived here. -/
theorem neg_mem_orthogonalSignPatterns {d : ι → ℝ} {s : ι → SignType}
    (hs : s ∈ orthogonalSignPatterns d) : -s ∈ orthogonalSignPatterns d := by
  obtain ⟨y, hy, hyd⟩ := hs
  refine ⟨-y, fun j => ?_, ?_⟩
  · rw [Pi.neg_apply, Left.sign_neg, hy j, Pi.neg_apply]
  · simp [neg_mul, Finset.sum_neg_distrib, hyd]

private lemma sign_coe (s : SignType) : SignType.sign (s : ℝ) = s := by
  cases s <;> simp

/-- **Orthant faces met by the orthogonal subspace.** For $d \in \mathbb R^N$, a sign pattern $s$
lies in $S(d)$, the set of sign patterns of the vectors orthogonal to $d$, if and only if the
products $s_j d_j$ are all $0$ or take both a positive and a negative value: the subspace
$\{y : y \cdot d = 0\}$ meets the orthant face of pattern $s$. This subspace is a hyperplane when
$d \ne 0$ and all of $\mathbb R^N$ when $d = 0$.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Supplementary Note 1, Remark 5.b)][xiao2017mapping],
which describes $S(d)$, for the difference $d$ of two samples, as the set of orthants crossed by
the hyperplane with normal vector $d$; the characterization is derived here. -/
theorem mem_orthogonalSignPatterns_iff (d : ι → ℝ) (s : ι → SignType) :
    s ∈ orthogonalSignPatterns d ↔
      (∀ j, (s j : ℝ) * d j = 0) ∨ ((∃ j, 0 < (s j : ℝ) * d j) ∧ ∃ k, (s k : ℝ) * d k < 0) := by
  -- the sign of `y j * d j` is that of `s j * d j`
  have hsign : ∀ (y : ι → ℝ), (∀ j, SignType.sign (y j) = s j) → ∀ j,
      SignType.sign (y j * d j) = SignType.sign ((s j : ℝ) * d j) := by
    intro y hy j
    rw [sign_mul, sign_mul, hy j, sign_coe]
  constructor
  · rintro ⟨y, hy, hyd⟩
    by_cases hz : ∀ j, (s j : ℝ) * d j = 0
    · exact Or.inl hz
    · right
      push Not at hz
      obtain ⟨j, hj⟩ := hz
      have hsj := hsign y hy j
      rcases hj.lt_or_gt with hneg | hpos
      · -- a negative term forces a positive one
        refine ⟨?_, j, hneg⟩
        by_contra hnone
        push Not at hnone
        have hle : ∀ k ∈ (univ : Finset ι), y k * d k ≤ 0 := by
          intro k _
          have hk := hsign y hy k
          have := hnone k
          rcases (this.lt_or_eq) with h | h
          · rw [sign_neg h] at hk
            exact (sign_eq_neg_one_iff.1 hk).le
          · rw [h, sign_zero] at hk
            exact (sign_eq_zero_iff.1 hk).le
        have hjneg : y j * d j < 0 := by
          rw [sign_neg hneg] at hsj
          exact sign_eq_neg_one_iff.1 hsj
        have := Finset.sum_lt_sum_of_nonempty ⟨j, mem_univ j⟩ (f := fun k => y k * d k)
          (g := fun _ => (0 : ℝ))
        have hlt : ∑ k, y k * d k < 0 :=
          lt_of_lt_of_le (Finset.sum_lt_sum (fun k hk => hle k hk) ⟨j, mem_univ j, hjneg⟩)
            (by simp)
        linarith
      · -- a positive term forces a negative one
        refine ⟨⟨j, hpos⟩, ?_⟩
        by_contra hnone
        push Not at hnone
        have hge : ∀ k ∈ (univ : Finset ι), 0 ≤ y k * d k := by
          intro k _
          have hk := hsign y hy k
          have := hnone k
          rcases (this.lt_or_eq) with h | h
          · rw [sign_pos h] at hk
            exact (sign_eq_one_iff.1 hk).le
          · rw [← h, sign_zero] at hk
            exact (sign_eq_zero_iff.1 hk).ge
        have hjpos : 0 < y j * d j := by
          rw [sign_pos hpos] at hsj
          exact sign_eq_one_iff.1 hsj
        have hlt : 0 < ∑ k, y k * d k :=
          lt_of_le_of_lt (by simp) (Finset.sum_lt_sum (fun k hk => hge k hk) ⟨j, mem_univ j, hjpos⟩)
        linarith
  · rintro (hz | ⟨⟨j, hj⟩, k, hk⟩)
    · refine ⟨fun j => (s j : ℝ), fun j => sign_coe _, ?_⟩
      exact Finset.sum_eq_zero fun j _ => hz j
    · -- weight the positive terms by `M` and the negative ones by `P`
      set u : ι → ℝ := fun l => (s l : ℝ) * d l with hu
      set P : ℝ := ∑ l, max (u l) 0 with hP
      set M : ℝ := ∑ l, max (-u l) 0 with hM
      have hPpos : 0 < P := lt_of_lt_of_le (lt_max_of_lt_left hj)
        (Finset.single_le_sum (f := fun l => max (u l) 0) (fun l _ => le_max_right _ _)
          (mem_univ j))
      have hMpos : 0 < M := lt_of_lt_of_le (lt_max_of_lt_left (neg_pos.2 hk))
        (Finset.single_le_sum (f := fun l => max (-u l) 0) (fun l _ => le_max_right _ _)
          (mem_univ k))
      set w : ι → ℝ := fun l => if 0 < u l then M else if u l < 0 then P else 1 with hw
      have hwpos : ∀ l, 0 < w l := by
        intro l
        simp only [hw]
        split_ifs <;> positivity
      have hterm : ∀ l, u l * w l = M * max (u l) 0 - P * max (-u l) 0 := by
        intro l
        simp only [hw]
        split_ifs with h1 h2
        · rw [max_eq_left h1.le, max_eq_right (by linarith)]
          ring
        · rw [max_eq_right h2.le, max_eq_left (by linarith)]
          ring
        · have : u l = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
          rw [this]
          simp
      refine ⟨fun l => (s l : ℝ) * w l, fun l => ?_, ?_⟩
      · rw [sign_mul, sign_coe, sign_pos (hwpos l), mul_one]
      · calc ∑ l, (s l : ℝ) * w l * d l = ∑ l, u l * w l :=
              Finset.sum_congr rfl fun l _ => by simp only [hu]; ring
          _ = ∑ l, (M * max (u l) 0 - P * max (-u l) 0) := Finset.sum_congr rfl fun l _ => hterm l
          _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hP, ← hM]
                      ring

/-- **The zero pattern is always admissible.** For a set $X$ of samples and a taxon $i$, the set
$\hat S_i$ of sign patterns lying in the set $S(x' - x)$ of sign patterns of the vectors orthogonal
to $x' - x$, for all $x, x' \in X$ with $x_i > 0$ and $x'_i > 0$, contains the zero pattern.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Supplementary Note 1, Remark 5.c)][xiao2017mapping];
the proof is derived here. -/
theorem zero_mem_admissibleSignPatterns (X : Set (ι → ℝ)) (i : ι) :
    0 ∈ admissibleSignPatterns X i :=
  fun _ _ _ _ _ _ => zero_mem_orthogonalSignPatterns _

/-- **The admissible patterns come in pairs.** For a set $X$ of samples and a taxon $i$, the set
$\hat S_i$ of sign patterns lying in the set $S(x' - x)$ of sign patterns of the vectors orthogonal
to $x' - x$, for all $x, x' \in X$ with $x_i > 0$ and $x'_i > 0$, is closed under negation.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Supplementary Note 1, Remark 5.c)][xiao2017mapping],
which says that $\hat S_i$ contains a triple $\{-\hat s_i, 0, \hat s_i\}$; the proof is derived
here. -/
theorem neg_mem_admissibleSignPatterns {X : Set (ι → ℝ)} {i : ι} {s : ι → SignType}
    (hs : s ∈ admissibleSignPatterns X i) : -s ∈ admissibleSignPatterns X i :=
  fun x hx x' hx' hxi hx'i => neg_mem_orthogonalSignPatterns (hs x hx x' hx' hxi hx'i)

/-- **One known sign fixes the pattern.** For a set $X$ of samples and a taxon $i$, let $\hat S_i$
be the set of sign patterns lying in the set $S(x' - x)$ of sign patterns of the vectors orthogonal
to $x' - x$, for all $x, x' \in X$ with $x_i > 0$ and $x'_i > 0$. Suppose
that $\hat S_i \subseteq \{-a, 0, a\}$ for a sign pattern $a$, and let $s \in \hat S_i$ have a
nonzero entry $s_j$. Then every $t \in \hat S_i$ with $t_j = s_j$ equals $s$: knowing the sign of
one nonzero entry of the $i$-th Jacobian row determines its sign pattern.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Results, "Inferring interaction types"; Supplementary
Note 1, Remark 5.d)][xiao2017mapping]; the proof is derived here. -/
theorem eq_of_mem_admissibleSignPatterns {X : Set (ι → ℝ)} {i : ι} {a s t : ι → SignType}
    (hsub : admissibleSignPatterns X i ⊆ {-a, 0, a}) (hs : s ∈ admissibleSignPatterns X i)
    (ht : t ∈ admissibleSignPatterns X i) {j : ι} (hj : s j ≠ 0) (htj : t j = s j) : t = s := by
  have hs' := hsub hs
  have ht' := hsub ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs' ht'
  have hsj0 : s ≠ 0 := fun h => hj (by simp [h])
  have ht0 : t ≠ 0 := fun h => hj (by rw [← htj, h, Pi.zero_apply])
  -- an entry equal to its own negation is zero
  rcases hs' with hs1 | hs1 | hs1
  · rcases ht' with ht1 | ht1 | ht1
    · rw [hs1, ht1]
    · exact absurd ht1 ht0
    · exfalso
      rw [hs1, ht1, Pi.neg_apply] at htj
      rw [hs1, Pi.neg_apply, SignType.self_eq_neg_iff.1 htj, neg_zero] at hj
      exact hj rfl
  · exact absurd hs1 hsj0
  · rcases ht' with ht1 | ht1 | ht1
    · exfalso
      rw [hs1, ht1, Pi.neg_apply] at htj
      rw [hs1, SignType.self_eq_neg_iff.1 htj.symm] at hj
      exact hj rfl
    · exact absurd ht1 ht0
    · rw [hs1, ht1]

/-! ### The generalized Lotka–Volterra case -/

/-- **Lotka–Volterra per-capita rates.** For intrinsic growth rates $r$ and an interaction matrix
$A$, the per-capita rates $f_i(x) = r_i + \sum_j a_{ij} x_j$ of the generalized Lotka–Volterra
model.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Results, "Inferring interaction strengths",
Eq. (2))][xiao2017mapping]. -/
def glvRates (r : ι → ℝ) (A : Matrix ι ι ℝ) : ι → (ι → ℝ) → ℝ :=
  fun i x => r i + ∑ j, A i j * x j

-- Unfolds `glvRates`.
theorem glvRates_apply (r : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) (x : ι → ℝ) :
    glvRates r A i x = r i + ∑ j, A i j * x j := by
  rw [glvRates]

/-- **The Lotka–Volterra rates are continuously differentiable.** For intrinsic growth rates $r$, an
interaction matrix $A$ and a taxon $i$, the per-capita rate $x \mapsto r_i + \sum_j a_{ij} x_j$ of
the generalized Lotka–Volterra model is continuously differentiable on $\mathbb R^N$.

Source: derived here. -/
theorem contDiff_glvRates (r : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) :
    ContDiff ℝ 1 (glvRates r A i) := by
  unfold glvRates
  fun_prop

/-- **Lotka–Volterra steady states.** For intrinsic growth rates $r$ and an interaction matrix
$A$, the steady states of $\dot x_i = x_i f_i(x)$ with $f_i(x) = r_i + \sum_j a_{ij} x_j$ are the
zeros of the generalized Lotka–Volterra vector field $x_i (r_i + \sum_j a_{ij} x_j)$.

Source: derived here. -/
theorem isSteadyState_glvRates_iff (r : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    IsSteadyState (glvRates r A) x ↔
      MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField r A x = 0 := by
  simp only [IsSteadyState, glvRates, funext_iff, Pi.zero_apply,
    MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField]

/-- **The Lotka–Volterra Jacobian is the interaction matrix.** For intrinsic growth rates $r$ and an
interaction matrix $A$, the Jacobian of the per-capita rates $r_i + \sum_j a_{ij} x_j$ is $A$ at
every state; its sign pattern is constant.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Results, "Inferring interaction
strengths")][xiao2017mapping]; the proof is derived here. -/
theorem jacobian_glvRates [DecidableEq ι] (r : ι → ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    jacobian (glvRates r A) x = A := by
  ext i j
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ k, A i k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k
  have hL : ∀ y, L y = ∑ k, A i k * y k := fun y => by
    simp [L]
  have h : HasFDerivAt (glvRates r A i) L x := by
    have := (L.hasFDerivAt (x := x)).const_add (r i)
    convert this using 1
    funext y
    simp only [glvRates, hL]
  simp only [jacobian, h.fderiv, hL, Pi.single_apply]
  simp

/-- **Lotka–Volterra samples satisfy a linear equation.** For intrinsic growth rates $r$ and an
interaction matrix $A$, every equilibrium $x$ of the generalized Lotka–Volterra system
$\dot x_i = x_i (r_i + \sum_j a_{ij} x_j)$ in which taxon $i$ is present ($x_i \ne 0$) satisfies
the linear equation $r_i + \sum_j a_{ij} x_j = 0$. It is the $i$-th component of the
equilibrium condition, specialized from Mathlib's `eq_zero_of_ne_zero_of_mul_left_eq_zero`.

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Supplementary Note 5, Eq. (S11) and
Theorem 3)][xiao2017mapping]; the proof is derived here. -/
theorem glv_steady_state_equation {r : ι → ℝ} {A : Matrix ι ι ℝ} {x : ι → ℝ}
    (hx : MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField r A x = 0) {i : ι}
    (hxi : x i ≠ 0) : r i + ∑ j, A i j * x j = 0 :=
  eq_zero_of_ne_zero_of_mul_left_eq_zero hxi (congrFun hx i)

-- If `N` or more points `p k` are affinely independent, the solutions `(b, d)` of
-- `d + b ⬝ p k = 0` for all `k` form a space of dimension at most one: every solution is a
-- multiple of any solution `(a, c) ≠ 0`.
private theorem eq_smul_of_affineIndependent {κ : Type*} [Fintype κ] {p : κ → ι → ℝ}
    (hp : AffineIndependent ℝ p) (hcard : Fintype.card ι ≤ Fintype.card κ)
    {a b : ι → ℝ} {c d : ℝ} (ha : ∀ k, c + ∑ j, a j * p k j = 0) (hne : a ≠ 0 ∨ c ≠ 0)
    (hb : ∀ k, d + ∑ j, b j * p k j = 0) : ∃ t : ℝ, b = t • a ∧ d = t * c := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k0⟩⟩
  · -- no samples, so no taxa
    have hι : IsEmpty ι := by
      rw [Fintype.card_eq_zero (α := κ), Nat.le_zero] at hcard
      exact Fintype.card_eq_zero_iff.1 hcard
    have hc : c ≠ 0 := hne.resolve_left fun h => h (Subsingleton.elim _ _)
    exact ⟨d / c, Subsingleton.elim _ _, by field_simp⟩
  · -- the differences `p k - p k0` are linearly independent
    have hu : LinearIndependent ℝ fun k : {k // k ≠ k0} => p k - p k0 := by
      have := (affineIndependent_iff_linearIndependent_vsub ℝ p k0).1 hp
      simpa [vsub_eq_sub] using this
    let M : Matrix {k // k ≠ k0} ι ℝ := Matrix.of fun k j => p k j - p k0 j
    have hrank : M.rank = Fintype.card {k // k ≠ k0} := by
      rw [Matrix.rank_eq_finrank_span_row]
      exact finrank_span_eq_card (b := M.row) hu
    have hker : ∀ {e : ι → ℝ} {g : ℝ}, (∀ k, g + ∑ j, e j * p k j = 0) →
        e ∈ LinearMap.ker M.mulVecLin := by
      intro e g he
      rw [LinearMap.mem_ker]
      funext k
      have h1 := he k
      have h2 := he k0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, M,
        Matrix.of_apply]
      have : ∑ j, (p k j - p k0 j) * e j = (g + ∑ j, e j * p k j) - (g + ∑ j, e j * p k0 j) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, h1, h2, sub_zero]
    have hdim : Module.finrank ℝ (LinearMap.ker M.mulVecLin) ≤ 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at h
      have hr : Module.finrank ℝ (LinearMap.range M.mulVecLin) = Fintype.card {k // k ≠ k0} :=
        (Matrix.finrank_range_mulVecLin M).trans hrank
      have hsub : Fintype.card {k // k ≠ k0} = Fintype.card κ - 1 := by
        rw [Fintype.card_subtype_compl (· = k0), Fintype.card_subtype_eq]
      omega
    have ha0 : a ≠ 0 := by
      rintro rfl
      have := ha k0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at this
      exact hne.elim (fun h => h rfl) fun h => h this
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hdim
    obtain ⟨t1, ht1⟩ := hv ⟨a, hker ha⟩
    obtain ⟨t2, ht2⟩ := hv ⟨b, hker hb⟩
    have ha' : t1 • (v : ι → ℝ) = a := congrArg Subtype.val ht1
    have hb' : t2 • (v : ι → ℝ) = b := congrArg Subtype.val ht2
    have ht10 : t1 ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha'
      exact ha0 ha'.symm
    have hba : b = (t2 / t1) • a := by
      rw [← ha', ← hb', smul_smul, div_mul_cancel₀ _ ht10]
    refine ⟨t2 / t1, hba, ?_⟩
    have h1 := ha k0
    have h2 := hb k0
    rw [hba] at h2
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h2
    have : ∑ j, a j * p k0 j = -c := by linarith
    rw [this] at h2
    linarith

/-- **Lotka–Volterra rows are identifiable up to scale.** For $N$ taxa, intrinsic growth rates $r$
and an interaction matrix $A$ whose $i$-th row and growth rate $(a_{i1}, \dots, a_{iN}, r_i)$ are
not all zero, let $N$ or more affinely independent equilibria $p_k$ of the generalized
Lotka–Volterra system $\dot x_i = x_i (r_i + \sum_j a_{ij} x_j)$ contain taxon $i$. Then every
$(b, d)$ with $d + \sum_j b_j p_{kj} = 0$ for all $k$ is $\lambda\,(a_{i1}, \dots, a_{iN}, r_i)$ for
some $\lambda$; and if $b_j = a_{ij} \ne 0$ for some $j$, or $d = r_i \ne 0$, then $b$ is the $i$-th
row and $d = r_i$. The hypothesis that $(a_{i1}, \dots, a_{iN}, r_i)$ is not zero matches the
source's assumption that every per-capita rate $f_i$ is a non-zero function (Supplementary Note 1,
Preliminaries).

Source: [Y. Xiao, M. T. Angulo, J. Friedman, M. K. Waldor, S. T. Weiss and Y.-Y. Liu, *Mapping the
ecological networks of microbial communities* (Results, "Inferring interaction strengths";
Supplementary Note 5)][xiao2017mapping], which says that $a_i$ lies in the one-dimensional space
orthogonal to the $(N - 1)$-dimensional hyperplane of the samples and that one known nonzero entry
fixes it, and, for the case $d = r_i \ne 0$, the ATLAS roadmap page *Sign-pattern and Lotka–Volterra
inference from steady-state samples*; the proof is derived here. -/
theorem glv_row_unique_up_to_scale {κ : Type*} [Fintype κ] {r : ι → ℝ} {A : Matrix ι ι ℝ}
    {i : ι} (hrow : A i ≠ 0 ∨ r i ≠ 0) {p : κ → ι → ℝ} (hp : AffineIndependent ℝ p)
    (hcard : Fintype.card ι ≤ Fintype.card κ)
    (heq : ∀ k, MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField r A (p k) = 0)
    (hpres : ∀ k, p k i ≠ 0) {b : ι → ℝ} {d : ℝ} (hb : ∀ k, d + ∑ j, b j * p k j = 0) :
    (∃ t : ℝ, b = t • A i ∧ d = t * r i) ∧
      ((∃ j, b j = A i j ∧ A i j ≠ 0) ∨ (d = r i ∧ r i ≠ 0) → b = A i ∧ d = r i) := by
  have ha : ∀ k, r i + ∑ j, A i j * p k j = 0 := fun k =>
    glv_steady_state_equation (heq k) (hpres k)
  obtain ⟨t, hbt, hdt⟩ := eq_smul_of_affineIndependent hp hcard ha hrow hb
  refine ⟨⟨t, hbt, hdt⟩, ?_⟩
  have ht : ∀ {u v : ℝ}, u = t * v → u = v → v ≠ 0 → t = 1 := by
    intro u v h1 h2 h3
    have : t * v = 1 * v := by rw [← h1, h2, one_mul]
    exact mul_right_cancel₀ h3 this
  rintro (⟨j, hj, hj0⟩ | ⟨hd, hr0⟩)
  · have h1 : b j = t * A i j := by rw [hbt]; rfl
    have := ht h1 hj hj0
    subst this
    exact ⟨by rw [hbt, one_smul], by rw [hdt, one_mul]⟩
  · have := ht hdt hd hr0
    subst this
    exact ⟨by rw [hbt, one_smul], by rw [hdt, one_mul]⟩

/-- **Carrying capacity.** For intrinsic growth rates $r$, an interaction matrix $A$ and a taxon
$i$ of the generalized Lotka–Volterra model, the ratio $K_i = -r_i / a_{ii}$; it is $0$ when
$a_{ii} = 0$, with quotients by $0$ read as $0$. It is read as the abundance of taxon $i$ in a
monoculture only when it is positive.

Source: the ATLAS roadmap page *Sign-pattern and Lotka–Volterra inference from steady-state
samples*. -/
noncomputable def carryingCapacity (r : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  -r i / A i i

omit [Fintype ι] in
-- Unfolds `carryingCapacity`.
theorem carryingCapacity_eq (r : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) :
    carryingCapacity r A i = -r i / A i i := by
  rw [carryingCapacity]

/-- **A zero of the Lotka–Volterra vector field on a coordinate axis.** For intrinsic growth rates
$r$, an interaction matrix $A$ and a taxon $i$ with $a_{ii} \ne 0$, the point of $\mathbb R^N$ whose
$i$-th coordinate is $K_i = -r_i / a_{ii}$ and whose other coordinates are $0$ is a zero of the
generalized Lotka–Volterra vector field $x \mapsto \bigl(x_k (r_k + \sum_j a_{kj} x_j)\bigr)_k$ on
$\mathbb R^N$. It is a nontrivial monoculture equilibrium, with taxon $i$ present, only when
$K_i > 0$: $K_i$ may be negative, and for $r_i = 0$ the point is the state in which every taxon is
absent.

Source: the ATLAS roadmap page *Sign-pattern and Lotka–Volterra inference from steady-state
samples*, which calls $K_i$ the carrying capacity of taxon $i$ in monoculture; the proof is derived
here. -/
theorem lvField_single_carryingCapacity [DecidableEq ι] {r : ι → ℝ} {A : Matrix ι ι ℝ} {i : ι}
    (hA : A i i ≠ 0) :
    MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField r A
      (Pi.single i (carryingCapacity r A i)) = 0 := by
  funext k
  simp only [MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField, Pi.zero_apply]
  by_cases hk : k = i
  · subst hk
    have : ∑ j, A k j * Pi.single (M := fun _ => ℝ) k (carryingCapacity r A k) j =
        A k k * carryingCapacity r A k := by
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
        (fun h => absurd (mem_univ k) h)]
      simp
    rw [this, carryingCapacity]
    field_simp
    ring
  · simp [Pi.single_apply, hk]

omit [Fintype ι] in
/-- **The carrying capacity does not fix the scale.** For intrinsic growth rates $r$, an interaction
matrix $A$, a taxon $i$ and $\lambda \ne 0$, multiplying $r$ and $A$ by $\lambda$ leaves the
carrying capacity $K_i = -r_i / a_{ii}$ unchanged. It is Mathlib's `mul_div_mul_left` for the
quotient $-r_i / a_{ii}$.

Source: the ATLAS roadmap page *Sign-pattern and Lotka–Volterra inference from steady-state
samples*; the proof is derived here. -/
theorem carryingCapacity_smul (r : ι → ℝ) (A : Matrix ι ι ℝ) (i : ι) {t : ℝ} (ht : t ≠ 0) :
    carryingCapacity (t • r) (t • A) i = carryingCapacity r A i := by
  simpa only [carryingCapacity, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_neg] using
    mul_div_mul_left (-r i) (A i i) ht

end Domains.Biology.Ecology.SteadyStateSignInference
