/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Martingale.Basic
public import MathlibExt.Probability.AzumaInequality
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Pathwise least-squares temporal differences

Least-squares temporal differences (LSTD) estimates the value function of a Markov chain from one
trajectory $X_0, \dots, X_{n-1}$ and features $\varphi_1, \dots, \varphi_d$. For $0 \le \gamma < 1$
and $n>0$, the pathwise Bellman operator on $\mathbb R^n$ has $(\hat T y)_t = r(X_t) + \gamma
y_{t+1}$ for $t + 1 < n$ and $(\hat T y)_{n-1} = r(X_{n-1})$. For $n=0$ it maps the empty vector to
itself. The pathwise LSTD solution $\hat v$ belongs to the span $F$ of the feature vectors
$(\varphi_i(X_t))_t$ and satisfies $\hat T \hat v - \hat v \perp F$.

* `existsUnique_and_norm_sub_le_of_projected_fixed_point`: for $0 \le \gamma < 1$, a
  $\gamma$-Lipschitz map $T$ on a real Hilbert space and a subspace $F$ with orthogonal projection
  $\Pi$, the equations $w \in F$, $Tw - w \perp F$ have exactly one solution $w$, and every vector
  $v$ satisfies $\|v - w\| \le \|v - \Pi v\| / \sqrt{1 - \gamma^2} + \|\Pi(Tv - v)\| / (1 -
  \gamma)$.
* `pathwiseLSTD_finite_sample`: for $0 \le \gamma<1$, $n,d\ge1$, a finite Markov chain with value
  $V$ of oscillation at most $B$, $|V|\le V_{\max}$ and $|\varphi_i|\le L$, write
  $\|u\|_n=\|u\|/\sqrt n$. For every $0<\delta<1$ there is an event of probability at least
  $1-\delta$ on which the empirical error is bounded by the empirical projection error divided by
  $\sqrt{1-\gamma^2}$ plus $\frac{\gamma
  L}{1-\gamma}\sqrt{d/\nu}(B\sqrt{2\log(2d/\delta)/n}+V_{\max}/n)$ simultaneously for all $\nu>0$
  such that each $y\in F$ has feature coefficients $\alpha$ with $\nu\|\alpha\|^2\le\|y\|_n^2$.

The concentration step applies Azuma's inequality (`azuma_inequality`) to the partial sums of
$\varphi_i(X_t) (V(X_{t+1}) - (PV)(X_t))$ for $t+1<n$, with a union bound over the features.

## References

* A. Lazaric, M. Ghavamzadeh and R. Munos, *Finite-Sample Analysis of Least-Squares Policy
  Iteration*, Journal of Machine Learning Research 13, 3041–3074, 2012, Sections 3 and 4:
  Theorem 1, Lemma 3 and their proofs.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open MeasureTheory Filter

/-! ### Projected fixed points -/

-- If `x ^ 2 ≤ a ^ 2 + (e + γ x) ^ 2` with `x, a, e ≥ 0` and `0 ≤ γ < 1`, then
-- `x ≤ a / √(1 - γ ^ 2) + e / (1 - γ)`.
private theorem le_of_sq_le_sq_add_sq {x a e γ : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (h : x ^ 2 ≤ a ^ 2 + (e + γ * x) ^ 2) :
    x ≤ a / √(1 - γ ^ 2) + e / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hc2 : 0 < 1 - γ ^ 2 := by nlinarith
  have hc : 0 < √(1 - γ ^ 2) := Real.sqrt_pos.2 hc2
  have hcc : √(1 - γ ^ 2) ^ 2 = 1 - γ ^ 2 := Real.sq_sqrt hc2.le
  set c := √(1 - γ ^ 2)
  set u := a / c with hu_def
  set β := e / (1 - γ) with hβ_def
  have hau : a = u * c := by rw [hu_def, div_mul_cancel₀ _ hc.ne']
  have heβ : e = β * (1 - γ) := by rw [hβ_def, div_mul_cancel₀ _ h1γ.ne']
  have hu : 0 ≤ u := div_nonneg ha hc.le
  have hβ : 0 ≤ β := div_nonneg he h1γ.le
  by_contra hlt'
  have hlt := not_le.1 hlt'
  rw [hau, heβ] at h
  have huc : (u * c) ^ 2 = u ^ 2 * (1 - γ ^ 2) := by rw [mul_pow, hcc]
  set Q := (1 + γ) * x ^ 2 - 2 * β * γ * x - u ^ 2 * (1 + γ) - β ^ 2 * (1 - γ)
  have hq : (1 - γ) * Q ≤ (1 - γ) * 0 := by
    simp only [Q]
    nlinarith [huc]
  have hq' : Q ≤ 0 := le_of_mul_le_mul_left hq h1γ
  have hx : 0 < x := lt_of_le_of_lt (add_nonneg hu hβ) hlt
  have hfac : 0 < (1 + γ) * (x + (u + β)) - 2 * β * γ := by
    nlinarith [mul_nonneg hβ h1γ.le, mul_nonneg hγ0 hu]
  have hprod : 0 < (x - (u + β)) * ((1 + γ) * (x + (u + β)) - 2 * β * γ) :=
    mul_pos (by linarith) hfac
  have hid : Q = (x - (u + β)) * ((1 + γ) * (x + (u + β)) - 2 * β * γ) + 2 * (u * β) := by
    simp only [Q]
    ring
  linarith [mul_nonneg hu hβ]

/-- **Projected fixed points of a contraction.** Let $E$ be a real Hilbert space, let $F$ be a
subspace of $E$ that has an orthogonal projection $\Pi$, let $0 \le \gamma < 1$, and let
$T : E \to E$ satisfy $\|Ty - Tz\| \le \gamma \|y - z\|$ for all $y, z$. Then exactly one vector
$w$ satisfies $w \in F$ and $\langle Tw - w, f \rangle = 0$ for every $f \in F$ (equivalently,
$w$ is the fixed point of $\Pi T$), and for this $w$ and every $v \in E$,
$$\|v - w\| \le \frac{\|v - \Pi v\|}{\sqrt{1 - \gamma^2}} + \frac{\|\Pi(Tv - v)\|}{1 - \gamma}.$$

Source: For the pathwise Bellman operator: A. Lazaric, M. Ghavamzadeh and R. Munos, *Finite-Sample
Analysis of Least-Squares Policy Iteration*, Journal of Machine Learning Research 13, 3041–3074,
2012, Section 3 for existence and uniqueness and Step 1 of the proof of Theorem 1 with inequality
(10) for the bound. Derived here: the extension to an arbitrary contraction on a real Hilbert space
with an orthogonally complemented subspace. -/
theorem existsUnique_and_norm_sub_le_of_projected_fixed_point {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] {T : E → E} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hT : ∀ y z, ‖T y - T z‖ ≤ γ * ‖y - z‖) :
    (∃! w, w ∈ K ∧ ∀ f ∈ K, inner ℝ (T w - w) f = 0) ∧
      ∀ w ∈ K, (∀ f ∈ K, inner ℝ (T w - w) f = 0) → ∀ v,
        ‖v - w‖ ≤ ‖v - K.starProjection v‖ / √(1 - γ ^ 2) +
          ‖K.starProjection (T v - v)‖ / (1 - γ) := by
  have hfix : ∀ w, w ∈ K → (∀ f ∈ K, inner ℝ (T w - w) f = 0) → K.starProjection (T w) = w :=
    fun w hw h => K.eq_starProjection_of_mem_of_inner_eq_zero hw h
  have hlip : ∀ y z, ‖K.starProjection (T y) - K.starProjection (T z)‖ ≤ γ * ‖y - z‖ :=
    fun y z => by
      rw [← map_sub]
      exact (K.norm_starProjection_apply_le _).trans (hT y z)
  have hbound : ∀ w ∈ K, (∀ f ∈ K, inner ℝ (T w - w) f = 0) → ∀ v,
      ‖v - w‖ ≤ ‖v - K.starProjection v‖ / √(1 - γ ^ 2) +
        ‖K.starProjection (T v - v)‖ / (1 - γ) := by
    intro w hw hortho v
    have hw' := hfix w hw hortho
    have hpyth : ‖v - w‖ ^ 2 = ‖v - K.starProjection v‖ ^ 2 + ‖K.starProjection v - w‖ ^ 2 := by
      have : v - w = (v - K.starProjection v) + (K.starProjection v - w) := by abel
      rw [this, sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_real
        (K.starProjection_inner_eq_zero v _ (K.sub_mem (K.starProjection_apply_mem v) hw))
    have htri : ‖K.starProjection v - w‖ ≤ ‖K.starProjection (T v - v)‖ + γ * ‖v - w‖ := by
      have : K.starProjection v - w =
          -K.starProjection (T v - v) + (K.starProjection (T v) - K.starProjection (T w)) := by
        rw [hw', map_sub]
        abel
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      exact add_le_add le_rfl (hlip v w)
    refine le_of_sq_le_sq_add_sq (norm_nonneg _) (norm_nonneg _) hγ0 hγ1 ?_
    rw [hpyth]
    gcongr
  refine ⟨?_, hbound⟩
  have hcontr : ContractingWith γ.toNNReal (fun y => K.starProjection (T y)) := by
    refine ⟨by rwa [Real.toNNReal_lt_one], LipschitzWith.of_dist_le_mul fun y z => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hγ0]
    exact hlip y z
  have hw0 : K.starProjection (T (ContractingWith.fixedPoint _ hcontr)) =
      ContractingWith.fixedPoint _ hcontr := ContractingWith.fixedPoint_isFixedPt hcontr
  set w0 := ContractingWith.fixedPoint _ hcontr
  refine ⟨w0, ⟨?_, fun f hf => ?_⟩, ?_⟩
  · rw [← hw0]
    exact K.starProjection_apply_mem _
  · have := K.starProjection_inner_eq_zero (T w0) f hf
    rwa [hw0] at this
  · rintro w ⟨hw, hortho⟩
    have h := hlip w w0
    rw [hfix w hw hortho, hw0] at h
    have : ‖w - w0‖ = 0 := by nlinarith [norm_nonneg (w - w0)]
    exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-! ### The pathwise Bellman operator -/

/-- **Pathwise Bellman operator.** For a natural number $n$, a real $\gamma$ and a reward vector
$r\in\mathbb R^n$, the map on $\mathbb R^n$ sends $y$ to the vector with $(\hat T y)_t = r_t +
\gamma y_{t+1}$ for $t+1<n$ and, if $n>0$, $(\hat T y)_{n-1}=r_{n-1}$. For $n=0$ it maps the empty
vector to itself.

Source: The pathwise Bellman operator of A. Lazaric, M. Ghavamzadeh and R. Munos, *Finite-Sample
Analysis of Least-Squares Policy Iteration*, Journal of Machine Learning Research 13, 3041–3074,
2012, Section 3. -/
def pathwiseBellman {n : ℕ} (γ : ℝ) (r : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun t => r t + γ * if h : (t : ℕ) + 1 < n then y ⟨t + 1, h⟩ else 0

-- The pathwise Bellman operator is a `γ`-contraction for the Euclidean norm.
private theorem norm_pathwiseBellman_sub_le {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (r : Fin n → ℝ)
    (y z : EuclideanSpace ℝ (Fin n)) :
    ‖pathwiseBellman γ r y - pathwiseBellman γ r z‖ ≤ γ * ‖y - z‖ := by
  set u := y - z
  let U : ℕ → ℝ := fun k => if h : k < n then u ⟨k, h⟩ ^ 2 else 0
  have hsq : ‖pathwiseBellman γ r y - pathwiseBellman γ r z‖ ^ 2 =
      γ ^ 2 * ∑ t : Fin n, U (t + 1) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [pathwiseBellman, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, U]
    by_cases h : (t : ℕ) + 1 < n
    · simp only [h, dite_true, u, PiLp.sub_apply]
      ring
    · simp [h]
  have hU : ‖u‖ ^ 2 = ∑ t : Fin n, U t := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [U, t.isLt]
  have hle : ∑ t : Fin n, U (t + 1) ≤ ∑ t : Fin n, U t := by
    rw [Fin.sum_univ_eq_sum_range (fun k => U (k + 1)), Fin.sum_univ_eq_sum_range U]
    have h1 := Finset.sum_range_succ' U n
    have h2 := Finset.sum_range_succ U n
    have hn : U n = 0 := by simp [U]
    have h0 : 0 ≤ U 0 := by
      simp only [U]
      split_ifs <;> positivity
    linarith
  have : ‖pathwiseBellman γ r y - pathwiseBellman γ r z‖ ^ 2 ≤ (γ * ‖u‖) ^ 2 := by
    rw [hsq, mul_pow, hU]
    gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hγ0 (norm_nonneg _))
    two_ne_zero).1 this

/-! ### The estimation error -/

-- If `|⟪ξ, fᵢ⟫| ≤ s` for every `i` and `Πξ = ∑ αᵢ fᵢ` with `ν ∑ αᵢ² ≤ ‖Πξ‖² / κ`, then
-- `‖Πξ‖ ≤ s √(d / (κ ν))`.
private theorem norm_starProjection_le_of_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (f : Fin d → E) (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] {ξ : E} {s κ ν : ℝ} (hs : 0 ≤ s) (hκ : 0 < κ) (hν : 0 < ν)
    (hξ : ∀ i, |inner ℝ ξ (f i)| ≤ s) {α : Fin d → ℝ} (hα : K.starProjection ξ = ∑ i, α i • f i)
    (hαν : ν * ∑ i, α i ^ 2 ≤ ‖K.starProjection ξ‖ ^ 2 / κ) :
    ‖K.starProjection ξ‖ ≤ s * √(d / (κ * ν)) := by
  set p := K.starProjection ξ
  have hpp : inner ℝ ξ p = ‖p‖ ^ 2 := by
    have h0 := K.starProjection_inner_eq_zero ξ p (K.starProjection_apply_mem ξ)
    rw [inner_sub_left, sub_eq_zero] at h0
    rw [h0, real_inner_self_eq_norm_sq]
  have hsum : inner ℝ ξ p = ∑ i, α i * inner ℝ ξ (f i) := by
    rw [hα, inner_sum]
    exact Finset.sum_congr rfl fun i _ => inner_smul_right _ _ _
  have hcs : (∑ i, α i * inner ℝ ξ (f i)) ^ 2 ≤ (∑ i, α i ^ 2) * (d * s ^ 2) := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    gcongr
    calc ∑ i, inner ℝ ξ (f i) ^ 2 ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hξ i) 2
      _ = d * s ^ 2 := by simp
  have hα2 : ∑ i, α i ^ 2 ≤ ‖p‖ ^ 2 / (κ * ν) := by
    rw [le_div_iff₀ (mul_pos hκ hν)]
    rw [le_div_iff₀ hκ] at hαν
    linarith
  have h4 : (‖p‖ ^ 2) ^ 2 ≤ ‖p‖ ^ 2 / (κ * ν) * (d * s ^ 2) := by
    calc (‖p‖ ^ 2) ^ 2 = (∑ i, α i * inner ℝ ξ (f i)) ^ 2 := by rw [← hpp, hsum]
      _ ≤ (∑ i, α i ^ 2) * (d * s ^ 2) := hcs
      _ ≤ ‖p‖ ^ 2 / (κ * ν) * (d * s ^ 2) := by gcongr
  rcases (sq_nonneg ‖p‖).eq_or_lt with h0 | hpos
  · have : ‖p‖ = 0 := by nlinarith [norm_nonneg p]
    rw [this]
    positivity
  · have h5 : ‖p‖ ^ 2 ≤ s ^ 2 * (d / (κ * ν)) := by
      have h6 : ‖p‖ ^ 2 * ‖p‖ ^ 2 ≤ ‖p‖ ^ 2 * (s ^ 2 * (d / (κ * ν))) := by
        have : ‖p‖ ^ 2 / (κ * ν) * (d * s ^ 2) = ‖p‖ ^ 2 * (s ^ 2 * (d / (κ * ν))) := by ring
        nlinarith [h4, this]
      exact le_of_mul_le_mul_left h6 hpos
    calc ‖p‖ = √(‖p‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(s ^ 2 * (d / (κ * ν))) := Real.sqrt_le_sqrt h5
      _ = s * √(d / (κ * ν)) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs]

/-! ### A trajectory of a finite Markov chain -/

section Trajectory

variable {Ω 𝒳 : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m0} [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]

omit [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] in
-- The increment `g(X_t) (V(X_{t+1}) - W(X_t))` of the noise martingale of a feature `g`, for
-- `t + 1 < n`; it is `0` afterwards.
private noncomputable def noiseIncrement (n : ℕ) (g V W : 𝒳 → ℝ) (X : ℕ → Ω → 𝒳) (t : ℕ)
    (ω : Ω) : ℝ :=
  if t + 1 < n then g (X t ω) * (V (X (t + 1) ω) - W (X t ω)) else 0

omit [IsProbabilityMeasure μ] in
-- A bounded measurable real function is integrable.
private theorem integrable_of_abs_le' [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs]
    exact hC ω)

omit [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] in
-- Every value of a function on a finite type is bounded by the sum of its absolute values.
private theorem abs_le_sum_abs [Fintype 𝒳] (g : 𝒳 → ℝ) (x : 𝒳) : |g x| ≤ ∑ z, |g z| :=
  Finset.single_le_sum (f := fun z => |g z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

omit [Fintype 𝒳] in
-- With `E[V(X_{t+1}) | ℱ_t] = W(X_t)` for `t + 1 < n`, the partial sums of the increments form a
-- martingale.
private theorem martingale_noiseSum [Finite 𝒳] {n : ℕ} {g V W : 𝒳 → ℝ} {X : ℕ → Ω → 𝒳}
    (hX : ∀ t, Measurable[ℱ t] (X t))
    (hmarkov : ∀ t, t + 1 < n → μ[fun ω => V (X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => W (X t ω)) :
    Martingale (fun k ω => ∑ t ∈ Finset.range k, noiseIncrement n g V W X t ω) ℱ μ := by
  have := Fintype.ofFinite 𝒳
  have hXt : ∀ t, Measurable[ℱ (t + 1)] (X t) := fun t => (hX t).mono (ℱ.mono t.le_succ) le_rfl
  have hmeasD : ∀ t, Measurable[ℱ (t + 1)] (noiseIncrement n g V W X t) := fun t => by
    unfold noiseIncrement
    by_cases h : t + 1 < n
    · simp only [h, ↓reduceIte]
      exact ((Measurable.of_discrete (f := g)).comp (hXt t)).mul
        (((Measurable.of_discrete (f := V)).comp (hX (t + 1))).sub
          ((Measurable.of_discrete (f := W)).comp (hXt t)))
    · simp only [h, ↓reduceIte]
      exact measurable_const
  have hbdD : ∀ t ω, |noiseIncrement n g V W X t ω| ≤
      (∑ z, |g z|) * ((∑ z, |V z|) + ∑ z, |W z|) := fun t ω => by
    have hC : 0 ≤ (∑ z, |g z|) * ((∑ z, |V z|) + ∑ z, |W z|) := by positivity
    unfold noiseIncrement
    split_ifs
    · rw [abs_mul]
      refine mul_le_mul (abs_le_sum_abs g _) ((abs_sub _ _).trans
        (add_le_add (abs_le_sum_abs V _) (abs_le_sum_abs W _))) (abs_nonneg _) ?_
      positivity
    · simpa using hC
  have hmeasZ : ∀ k, Measurable[ℱ k] fun ω => ∑ t ∈ Finset.range k, noiseIncrement n g V W X t ω :=
    fun k => Finset.measurable_sum _ fun t ht =>
      (hmeasD t).mono (ℱ.mono (by simp only [Finset.mem_range] at ht; omega)) le_rfl
  have hintD : ∀ t, Integrable (noiseIncrement n g V W X t) μ := fun t =>
    integrable_of_abs_le' ((hmeasD t).mono (ℱ.le _) le_rfl) (hbdD t)
  refine martingale_of_condExp_sub_eq_zero_nat (fun k => (hmeasZ k).stronglyMeasurable)
    (fun k => integrable_finsetSum _ fun t _ => hintD t) fun k => ?_
  have hdiff : (fun ω => ∑ t ∈ Finset.range (k + 1), noiseIncrement n g V W X t ω) -
      (fun ω => ∑ t ∈ Finset.range k, noiseIncrement n g V W X t ω) =
        noiseIncrement n g V W X k := by
    funext ω
    simp [Finset.sum_range_succ]
  rw [hdiff]
  by_cases h : k + 1 < n
  · have hD : noiseIncrement n g V W X k =
        (fun ω => g (X k ω)) * ((fun ω => V (X (k + 1) ω)) - fun ω => W (X k ω)) := by
      funext ω
      simp [noiseIncrement, h]
    have hXm : ∀ t, Measurable (X t) := fun t => (hX t).mono (ℱ.le t) le_rfl
    have hgk : StronglyMeasurable[ℱ k] fun ω => g (X k ω) :=
      ((Measurable.of_discrete (f := g)).comp (hX k)).stronglyMeasurable
    have hWk : StronglyMeasurable[ℱ k] fun ω => W (X k ω) :=
      ((Measurable.of_discrete (f := W)).comp (hX k)).stronglyMeasurable
    have hintV : Integrable (fun ω => V (X (k + 1) ω)) μ :=
      integrable_of_abs_le' ((Measurable.of_discrete (f := V)).comp (hXm (k + 1)))
        fun ω => abs_le_sum_abs V _
    have hintW : Integrable (fun ω => W (X k ω)) μ :=
      integrable_of_abs_le' ((Measurable.of_discrete (f := W)).comp (hXm k))
        fun ω => abs_le_sum_abs W _
    rw [hD]
    have hsub := condExp_sub hintV hintW (ℱ k) (μ := μ)
    rw [condExp_of_stronglyMeasurable (ℱ.le k) hWk hintW] at hsub
    have hzero : μ[(fun ω => V (X (k + 1) ω)) - fun ω => W (X k ω) | ℱ k] =ᵐ[μ] 0 := by
      filter_upwards [hsub, hmarkov k h] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, sub_self]
      rfl
    have hprod := condExp_mul_of_stronglyMeasurable_left hgk
      (by rw [← hD]; exact hintD k) (hintV.sub hintW) (μ := μ)
    filter_upwards [hprod, hzero] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  · have hD : noiseIncrement n g V W X k = 0 := by
      funext ω
      simp [noiseIncrement, h]
    rw [hD, condExp_zero]

omit [Fintype 𝒳] in
-- Two-sided Azuma bound for the noise martingale: with increments bounded by `c`, for `a > 0`,
-- `P(a < |∑_{t < m} D_t|) ≤ 2 exp(-a² / (2 m c²))`.
private theorem measureReal_lt_abs_noiseSum_le [Finite 𝒳] {n : ℕ} {g V W : 𝒳 → ℝ} {X : ℕ → Ω → 𝒳}
    (hX : ∀ t, Measurable[ℱ t] (X t))
    (hmarkov : ∀ t, t + 1 < n → μ[fun ω => V (X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => W (X t ω))
    {c : ℝ} (hc : ∀ t ω, |noiseIncrement n g V W X t ω| ≤ c) (m : ℕ) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a < |∑ t ∈ Finset.range m, noiseIncrement n g V W X t ω|} ≤
      2 * Real.exp (-a ^ 2 / (2 * (m * c ^ 2))) := by
  set Z : ℕ → Ω → ℝ := fun k ω => ∑ t ∈ Finset.range k, noiseIncrement n g V W X t ω
  have hZ : Martingale Z ℱ μ := martingale_noiseSum hX hmarkov
  have hinc : ∀ i ∈ Finset.Icc 1 m, ∀ ω, |Z i ω - Z (i - 1) ω| ≤ c := by
    intro i hi ω
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by simp only [Finset.mem_Icc] at hi; omega⟩
    simp only [Z, Finset.sum_range_succ, Nat.add_sub_cancel, add_sub_cancel_left]
    exact hc j ω
  have hinc' : ∀ i ∈ Finset.Icc 1 m, ∀ ω, |(-Z) i ω - (-Z) (i - 1) ω| ≤ c := fun i hi ω => by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hinc i hi ω
  have hsum : ∑ _i ∈ Finset.Icc 1 m, c ^ 2 = m * c ^ 2 := by simp
  have h1 := MathlibExt.Probability.AzumaInequalityWanted.azuma_inequality hZ m (fun _ => c)
    hinc ha
  have h2 := MathlibExt.Probability.AzumaInequalityWanted.azuma_inequality hZ.neg m
    (fun _ => c) hinc' ha
  rw [hsum] at h1 h2
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω => by simp [Z]
  calc μ.real {ω | a < |Z m ω|}
      ≤ μ.real ({ω | a ≤ Z m ω - Z 0 ω} ∪ {ω | a ≤ (-Z) m ω - (-Z) 0 ω}) := by
        refine measureReal_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply, hZ0, sub_zero, neg_zero]
          at hω ⊢
        rcases lt_abs.1 hω with h | h
        · exact Or.inl h.le
        · exact Or.inr h.le
    _ ≤ μ.real {ω | a ≤ Z m ω - Z 0 ω} + μ.real {ω | a ≤ (-Z) m ω - (-Z) 0 ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-a ^ 2 / (2 * (m * c ^ 2))) := by linarith

omit [Fintype 𝒳] [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳] in
-- The residual of the pathwise Bellman operator at the values `V(x_t)` along a path `x`, paired
-- with a feature `g`: when `V = r + γ W`, it is `γ (∑_{k < n-1} g(x_k)(V(x_{k+1}) - W(x_k))
-- - g(x_{n-1}) W(x_{n-1}))`.
private theorem inner_pathwiseBellman_sub {n : ℕ} (hn : 0 < n) (γ : ℝ) (r V W g : 𝒳 → ℝ)
    (x : ℕ → 𝒳) (hV : ∀ z, V z = r z + γ * W z) :
    inner ℝ (pathwiseBellman γ (fun t : Fin n => r (x t))
        (WithLp.toLp 2 fun t : Fin n => V (x t)) - WithLp.toLp 2 fun t : Fin n => V (x t))
      (WithLp.toLp 2 fun t : Fin n => g (x t)) =
      γ * (∑ k ∈ Finset.range (n - 1), g (x k) * (V (x (k + 1)) - W (x k)) -
        g (x (n - 1)) * W (x (n - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let G : ℕ → ℝ := fun k => g (x k) * ((if k + 1 < m + 1 then V (x (k + 1)) else 0) - W (x k))
  have hterm : ∀ t : Fin (m + 1), inner ℝ ((pathwiseBellman γ (fun t : Fin (m + 1) => r (x t))
      (WithLp.toLp 2 fun t : Fin (m + 1) => V (x t)) -
        WithLp.toLp 2 fun t : Fin (m + 1) => V (x t)) t) (g (x t)) = γ * G t := fun t => by
    simp only [pathwiseBellman, PiLp.sub_apply, G]
    rw [hV (x t)]
    by_cases h : (t : ℕ) + 1 < m + 1
    · simp only [h, dite_true, ↓reduceIte]
      simp
      ring
    · simp only [h, dite_false, ↓reduceIte]
      simp
      ring
  rw [PiLp.inner_apply]
  simp only at hterm ⊢
  rw [Finset.sum_congr rfl fun t _ => hterm t, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => G k), Finset.sum_range_succ]
  have hlt : ∀ k ∈ Finset.range m, G k = g (x k) * (V (x (k + 1)) - W (x k)) := fun k hk => by
    simp only [Finset.mem_range] at hk
    simp [G, hk]
  rw [Finset.sum_congr rfl hlt]
  simp only [G, lt_irrefl, ↓reduceIte, Nat.add_sub_cancel]
  ring

-- If `m ≤ n` and `0 < n`, then `√(2 m l) / n ≤ √(2 l / n)`.
private theorem sqrt_div_le_sqrt {m n l : ℝ} (hm0 : 0 ≤ m) (hmn : m ≤ n) (hn : 0 < n) :
    √(2 * m * l) / n ≤ √(2 * l / n) := by
  rcases le_or_gt l 0 with hl | hl
  · rw [Real.sqrt_eq_zero'.2 (by nlinarith), zero_div]
    exact Real.sqrt_nonneg _
  · refine (Real.le_sqrt (by positivity) (by positivity)).2 ?_
    rw [div_pow, Real.sq_sqrt (by positivity), div_le_div_iff₀ (by positivity) hn]
    nlinarith [mul_le_mul_of_nonneg_left hmn (mul_nonneg hl.le hn.le)]

/-- **Pathwise LSTD: a finite-sample bound.** Let $\mathcal X$ be a finite set of states, with
transition probabilities $P(x, y)$, nonnegative and summing to $1$ over $y$, rewards $r(x)$ and
a discount $0 \le \gamma < 1$, and let $V$ satisfy
$V(x) = r(x) + \gamma \sum_y P(x, y) V(y)$, $V(x) - V(y) \le B$ and $|V(x)| \le V_{\max}$
for all states $x, y$. Let $\varphi_1, \dots, \varphi_d$ be real functions on the states with
$|\varphi_i| \le L$. On a probability space with a filtration $(\mathcal F_t)_{t \ge 0}$, let
$X_0, X_1, \dots$ be random states with $X_t$ measurable for $\mathcal F_t$ and
$E[V(X_{t+1}) \mid \mathcal F_t] = \sum_y P(X_t, y) V(y)$ for $t + 1 < n$, as for a Markov
chain with transition probabilities $P$.

Along a path, write $\mathbb R^n$ for the vectors indexed by the times $t < n$, with the empirical
norm $\|u\|_n = \bigl(\frac1n \sum_{t < n} u_t^2\bigr)^{1/2}$. Let $v = (V(X_t))_t$, let $F$ be the
span of the feature vectors $(\varphi_i(X_t))_t$, let $\Pi$ be the orthogonal projection onto $F$,
and let $\hat T$ be the pathwise Bellman operator, $(\hat T y)_t = r(X_t) + \gamma y_{t+1}$ for $t +
1 < n$ and $(\hat T y)_{n-1} = r(X_{n-1})$ if $n>0$. For $n=0$ the only vector is empty and its
empirical norm is zero, with $1/0=0$. For $d=0$ the span is zero and the noise term is zero, with
$\log 0=0$. For $\delta\ge1$ the event may be empty; the real square root is zero on negative
inputs. Then:
1. along every path, exactly one vector $\hat v \in F$ has $\hat T \hat v - \hat v$ orthogonal
   to $F$: the pathwise LSTD solution;
2. for every $\delta > 0$ there is an event of probability at least $1 - \delta$ on which, for
   every $\nu > 0$ such that each $y \in F$ is $\sum_i \alpha_i (\varphi_i(X_t))_t$ for some
   real numbers $\alpha_i$ with $\nu \sum_i \alpha_i^2 \le \|y\|_n^2$, the pathwise LSTD
   solution satisfies the bound below.

$$\|v - \hat v\|_n \le \frac{\|v - \Pi v\|_n}{\sqrt{1 - \gamma^2}} +
\frac{\gamma L}{1 - \gamma} \sqrt{\frac d\nu}
\Bigl(B \sqrt{\frac{2 \log(2d/\delta)}{n}} + \frac{V_{\max}}{n}\Bigr).$$

Source: For item 1, Section 3, and for item 2, Theorem 1 and its proof using Lemma 3 of A. Lazaric,
M. Ghavamzadeh and R. Munos, *Finite-Sample Analysis of Least-Squares Policy Iteration*, Journal of
Machine Learning Research 13, 3041–3074, 2012. Their bound uses a Markov chain, $2V_{\max}$ in place
of $B$ and the smallest positive eigenvalue of the empirical Gram matrix. The finite-state version
here uses the conditional-mean hypothesis, an oscillation bound and any admissible $\nu$. -/
theorem pathwiseLSTD_finite_sample {n d : ℕ} {γ B Vmax L δ : ℝ} {P : 𝒳 → 𝒳 → ℝ}
    {r V : 𝒳 → ℝ} {φ : Fin d → 𝒳 → ℝ} {X : ℕ → Ω → 𝒳} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP : (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1)
    (hV : ∀ x, V x = r x + γ * ∑ y, P x y * V y) (hB : ∀ x y, V x - V y ≤ B)
    (hVmax : ∀ x, |V x| ≤ Vmax) (hφ : ∀ i x, |φ i x| ≤ L) (hX : ∀ t, Measurable[ℱ t] (X t))
    (hmarkov : ∀ t, t + 1 < n →
      μ[fun ω => V (X (t + 1) ω) | ℱ t] =ᵐ[μ] fun ω => ∑ y, P (X t ω) y * V y)
    (hδ : 0 < δ) :
    let feat : Ω → Fin d → EuclideanSpace ℝ (Fin n) :=
      fun ω i => WithLp.toLp 2 fun t => φ i (X t ω)
    let v : Ω → EuclideanSpace ℝ (Fin n) := fun ω => WithLp.toLp 2 fun t => V (X t ω)
    let T : Ω → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun ω => pathwiseBellman γ fun t => r (X t ω)
    (∀ ω, ∃! w, w ∈ Submodule.span ℝ (Set.range (feat ω)) ∧
      ∀ f ∈ Submodule.span ℝ (Set.range (feat ω)), inner ℝ (T ω w - w) f = 0) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E, ∀ ν > 0,
      (∀ y ∈ Submodule.span ℝ (Set.range (feat ω)), ∃ α : Fin d → ℝ,
        y = ∑ i, α i • feat ω i ∧ ν * ∑ i, α i ^ 2 ≤ ‖y‖ ^ 2 / n) →
      ∀ w ∈ Submodule.span ℝ (Set.range (feat ω)),
        (∀ f ∈ Submodule.span ℝ (Set.range (feat ω)), inner ℝ (T ω w - w) f = 0) →
        ‖v ω - w‖ / √n ≤
          ‖v ω - (Submodule.span ℝ (Set.range (feat ω))).starProjection (v ω)‖ / √n /
              √(1 - γ ^ 2) +
            γ * L / (1 - γ) * √(d / ν) * (B * √(2 * Real.log (2 * d / δ) / n) + Vmax / n) := by
  intro feat v T
  have hTlip : ∀ ω y z, ‖T ω y - T ω z‖ ≤ γ * ‖y - z‖ := fun ω y z =>
    norm_pathwiseBellman_sub_le hγ0 _ y z
  refine ⟨fun ω => (existsUnique_and_norm_sub_le_of_projected_fixed_point
    (Submodule.span ℝ (Set.range (feat ω))) hγ0 hγ1 (hTlip ω)).1, ?_⟩
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := by simpa using hB (X 0 ω₀) (X 0 ω₀)
  set PV : 𝒳 → ℝ := fun x => ∑ y, P x y * V y with hPV
  have hPVB : ∀ x y, |V y - PV x| ≤ B := fun x y => by
    have hrow : V y - PV x = ∑ z, P x z * (V y - V z) := by
      simp only [PV, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2 x, one_mul]
    rw [hrow, abs_le]
    constructor
    · calc -B = ∑ z, P x z * -B := by rw [← Finset.sum_mul, hP.2 x, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (by linarith [hB z y]) (hP.1 x z)
    · calc _ ≤ ∑ z, P x z * B := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hB y z) (hP.1 x z)
        _ = B := by rw [← Finset.sum_mul, hP.2 x, one_mul]
  have hPVmax : ∀ x, |PV x| ≤ Vmax := fun x => by
    calc |PV x| ≤ ∑ y, |P x y * V y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, P x y * Vmax := Finset.sum_le_sum fun y _ => by
          rw [abs_mul, abs_of_nonneg (hP.1 x y)]
          exact mul_le_mul_of_nonneg_left (hVmax y) (hP.1 x y)
      _ = Vmax := by rw [← Finset.sum_mul, hP.2 x, one_mul]
  set m := n - 1 with hm
  set l := Real.log (2 * d / δ) with hl_def
  set a := L * B * √(2 * m * l) with ha_def
  set Z : Fin d → Ω → ℝ := fun i ω => ∑ t ∈ Finset.range m, noiseIncrement n (φ i) V PV X t ω
  have hL : ∀ _i : Fin d, 0 ≤ L := fun i => (abs_nonneg _).trans (hφ i (X 0 ω₀))
  have hc : ∀ i t ω, |noiseIncrement n (φ i) V PV X t ω| ≤ L * B := fun i t ω => by
    unfold noiseIncrement
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hφ i _) (hPVB _ _) (abs_nonneg _) (hL i)
    · simpa using mul_nonneg (hL i) hB0
  have hXm : ∀ t, Measurable (X t) := fun t => (hX t).mono (ℱ.le t) le_rfl
  have hZm : ∀ i, Measurable (Z i) := fun i => Finset.measurable_sum _ fun t _ => by
    unfold noiseIncrement
    by_cases h : t + 1 < n
    · simp only [h, ↓reduceIte]
      exact ((Measurable.of_discrete (f := φ i)).comp (hXm t)).mul
        (((Measurable.of_discrete (f := V)).comp (hXm (t + 1))).sub
          ((Measurable.of_discrete (f := PV)).comp (hXm t)))
    · simp only [h, ↓reduceIte]
      exact measurable_const
  set E := {ω | ∀ i, |Z i ω| ≤ a} with hE_def
  have hEm : MeasurableSet E := by
    have : E = ⋂ i, {ω | |Z i ω| ≤ a} := by
      ext ω
      simp [E]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (continuous_abs.measurable.comp (hZm i)) measurable_const
  refine ⟨E, hEm, ?_, ?_⟩
  · -- The event has probability at least `1 - δ`, by Azuma's inequality and a union bound.
    rcases le_or_gt 1 δ with hδ1 | hδ1
    · linarith [measureReal_nonneg (μ := μ) (s := E)]
    have hbad : ∀ i : Fin d, μ.real {ω | a < |Z i ω|} ≤ δ / d := fun i => by
      have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
      have hl : 0 < l := Real.log_pos (by rw [lt_div_iff₀ hδ]; nlinarith)
      by_cases hmc : (m : ℝ) * (L * B) = 0
      · have hempty : {ω | a < |Z i ω|} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          have hbd : |Z i ω| ≤ m * (L * B) := by
            calc |Z i ω| ≤ ∑ t ∈ Finset.range m, |noiseIncrement n (φ i) V PV X t ω| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _t ∈ Finset.range m, L * B := Finset.sum_le_sum fun t _ => hc i t ω
              _ = m * (L * B) := by simp
          have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg (hL i) hB0) (Real.sqrt_nonneg _)
          linarith
        rw [hempty, measureReal_empty]
        positivity
      · have hcpos : 0 < L * B :=
          lt_of_le_of_ne (mul_nonneg (hL i) hB0) (Ne.symm (right_ne_zero_of_mul hmc))
        have hmpos : 0 < (m : ℝ) :=
          lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm (left_ne_zero_of_mul hmc))
        have hapos : 0 < a := mul_pos hcpos (Real.sqrt_pos.2 (by positivity))
        have h := measureReal_lt_abs_noiseSum_le (g := φ i) hX hmarkov (hc i) m hapos
        have hexp : -a ^ 2 / (2 * (m * (L * B) ^ 2)) = -l := by
          rw [ha_def, mul_pow, Real.sq_sqrt (by positivity),
            show (L * B) ^ 2 * (2 * m * l) = l * (2 * (m * (L * B) ^ 2)) by ring, neg_div,
            mul_div_assoc, div_self (by positivity), mul_one]
        rw [hexp, Real.exp_neg, Real.exp_log (by positivity)] at h
        calc _ ≤ 2 * (2 * d / δ)⁻¹ := h
          _ = δ / d := by field_simp
    have hunion : Eᶜ ⊆ ⋃ i, {ω | a < |Z i ω|} := by
      intro ω hω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
      obtain ⟨i, hi⟩ := hω
      exact Set.mem_iUnion.2 ⟨i, hi⟩
    have hcompl : μ.real Eᶜ ≤ δ := by
      calc μ.real Eᶜ ≤ μ.real (⋃ i, {ω | a < |Z i ω|}) := measureReal_mono hunion
        _ ≤ ∑ i, μ.real {ω | a < |Z i ω|} := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _i : Fin d, δ / d := Finset.sum_le_sum fun i _ => hbad i
        _ ≤ δ := by
          rcases Nat.eq_zero_or_pos d with hd | hd
          · subst hd
            simp only [Finset.univ_eq_empty, Finset.sum_empty]
            exact hδ.le
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have : (0 : ℝ) < d := by exact_mod_cast hd
            rw [mul_div_cancel₀ _ this.ne']
    rw [probReal_compl_eq_one_sub hEm] at hcompl
    linarith
  · -- On the event, the deterministic bound and the estimation error give the result.
    intro ω hω ν hν hrep w hw hortho
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have : v ω - w = 0 := Subsingleton.elim _ _
      simp [this]
    set K := Submodule.span ℝ (Set.range (feat ω))
    set ξ := T ω (v ω) - v ω
    have hbound := (existsUnique_and_norm_sub_le_of_projected_fixed_point K hγ0 hγ1
      (hTlip ω)).2 w hw hortho (v ω)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hsqrtn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnR
    have h1γ : 0 < 1 - γ := by linarith
    -- The estimation error `‖Π ξ‖ / √n`.
    have hkey : ‖K.starProjection ξ‖ / √n ≤
        γ * L * √(d / ν) * (B * √(2 * l / n) + Vmax / n) := by
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        obtain ⟨α, hα, -⟩ := hrep _ (K.starProjection_apply_mem ξ)
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hα
        simp [hα]
      have hL0 : 0 ≤ L := hL ⟨0, hd⟩
      have hs0 : 0 ≤ γ * (a + L * Vmax) := by
        have : 0 ≤ Vmax := (abs_nonneg _).trans (hVmax (X 0 ω₀))
        have : 0 ≤ a := mul_nonneg (mul_nonneg hL0 hB0) (Real.sqrt_nonneg _)
        positivity
      have hξi : ∀ i, |inner ℝ ξ (feat ω i)| ≤ γ * (a + L * Vmax) := fun i => by
        have hid := inner_pathwiseBellman_sub hn γ r V PV (φ i) (fun t => X t ω) hV
        have hZi : Z i ω = ∑ k ∈ Finset.range (n - 1),
            φ i (X k ω) * (V (X (k + 1) ω) - PV (X k ω)) :=
          Finset.sum_congr rfl fun k hk => by
            simp only [Finset.mem_range] at hk
            simp [noiseIncrement, show k + 1 < n by omega]
        change |inner ℝ (pathwiseBellman γ (fun t : Fin n => r (X t ω))
          (WithLp.toLp 2 fun t : Fin n => V (X t ω)) - WithLp.toLp 2 fun t : Fin n => V (X t ω))
          (WithLp.toLp 2 fun t : Fin n => φ i (X t ω))| ≤ _
        rw [hid, ← hZi, abs_mul, abs_of_nonneg hγ0]
        refine mul_le_mul_of_nonneg_left ?_ hγ0
        calc |Z i ω - φ i (X (n - 1) ω) * PV (X (n - 1) ω)|
            ≤ |Z i ω| + |φ i (X (n - 1) ω) * PV (X (n - 1) ω)| := abs_sub _ _
          _ ≤ a + L * Vmax := by
            rw [abs_mul]
            exact add_le_add (hω i) (mul_le_mul (hφ i _) (hPVmax _) (abs_nonneg _) hL0)
      obtain ⟨α, hα, hαν⟩ := hrep _ (K.starProjection_apply_mem ξ)
      have hp := norm_starProjection_le_of_inner_le (feat ω) K hs0 hnR hν hξi hα hαν
      have hsq : √(d / (n * ν)) = √(d / ν) / √n := by
        rw [show (d : ℝ) / (n * ν) = d / ν / n by field_simp, Real.sqrt_div (by positivity)]
      have hmn : √(2 * m * l) / n ≤ √(2 * l / n) :=
        sqrt_div_le_sqrt (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) hnR
      calc ‖K.starProjection ξ‖ / √n ≤ γ * (a + L * Vmax) * √(d / (n * ν)) / √n :=
            div_le_div_of_nonneg_right hp hsqrtn.le
        _ = γ * L * √(d / ν) * (B * (√(2 * m * l) / n) + Vmax / n) := by
            rw [hsq, ha_def]
            field_simp
            rw [Real.sq_sqrt hnR.le]
        _ ≤ γ * L * √(d / ν) * (B * √(2 * l / n) + Vmax / n) := by
            gcongr
    calc ‖v ω - w‖ / √n
        ≤ (‖v ω - K.starProjection (v ω)‖ / √(1 - γ ^ 2) + ‖K.starProjection ξ‖ / (1 - γ)) / √n :=
          div_le_div_of_nonneg_right hbound hsqrtn.le
      _ = ‖v ω - K.starProjection (v ω)‖ / √n / √(1 - γ ^ 2) +
          ‖K.starProjection ξ‖ / √n / (1 - γ) := by ring
      _ ≤ ‖v ω - K.starProjection (v ω)‖ / √n / √(1 - γ ^ 2) +
          γ * L * √(d / ν) * (B * √(2 * l / n) + Vmax / n) / (1 - γ) := by gcongr
      _ = _ := by ring

end Trajectory

end Cslib.Algorithms.Lean.MarkovDecision
