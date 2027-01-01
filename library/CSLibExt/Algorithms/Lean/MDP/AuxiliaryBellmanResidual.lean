/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BellmanResidualBound
public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
import Mathlib.Analysis.Convex.Mul

/-!
# Bellman residual minimisation from single samples with an auxiliary function

Fix a deterministic policy `σ` of a finite discounted Markov decision process, with Bellman
operator `T` and value `V`, and a law `μ` on the states. With one next state `Y` per sampled state
`X`, the squared one-sample residual `(f(X) - r(X) - γ f(Y))²` is biased by `γ²` times the
conditional variance of `f(Y)`. Subtracting `(h(X) - r(X) - γ f(Y))²` for an auxiliary function
`h` cancels it: the expected difference is `‖f - Tf‖² - ‖h - Tf‖²` in `L²(μ)`. Maximising over
`h` in a class `F` leaves `‖f - Tf‖²` minus the distance from `Tf` to `F`; over a linear class it
is the least-squares temporal-difference criterion `‖f - ΠTf‖²`. For a finite class, a minimiser
of the empirical maximum over `h` has residual at most the best residual in the class, plus how
well the class contains the images `Tf`, plus twice the uniform deviation.

## Implementation notes

The samples are maps `Fin N → Ω → S × S` on a probability space, independent, with the point
masses of their common law given explicitly. The class is indexed by a finite type. A minimiser
of the empirical maximum over `h` is described without maxima: for all `j` and `k` there is `k'`
with the empirical loss of `(k̂, k)` at most that of `(j, k')`.

## References

* A. Antos, Cs. Szepesvári and R. Munos, *Learning near-optimal policies with Bellman-residual
  minimization based fitted policy iteration and a single sample path*, Machine Learning 71(1),
  89–129, 2008, Section 3 (read in the authors' manuscript of 46 pages).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open MeasureTheory ProbabilityTheory Real Simplex

variable {S A : Type*} [Fintype S] [DecidableEq S] {M : MDP S A ℝ} {γ : ℝ}

omit [DecidableEq S] in
-- The expectation of a function of a random pair, as a sum over the point masses of its law.
private theorem integral_comp_eq_sum_pair [MeasurableSpace S] [MeasurableSingletonClass S]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → S × S} (hZ : Measurable Z) (g : S × S → ℝ) :
    ∫ ω, g (Z ω) ∂P = ∑ z, P.real (Z ⁻¹' {z}) * g z := by
  rw [← integral_map hZ.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun z _ => by
    rw [map_measureReal_apply hZ (measurableSet_singleton z), smul_eq_mul]

-- The value error is at most `√C / (1 - γ)` times the residual, when the discounted state
-- distributions from `ν` are at most `C μ`.
private theorem sqrt_sum_value_sub_sq_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (σ : S → A) {μ ν : S → ℝ} {C : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ s, 0 ≤ ν s)
    (hC : ∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x ≤
      C * μ x) (g : S → ℝ) :
    √(∑ s, ν s * (policyValue M γ hM hγ0 hγ1 σ s - g s) ^ 2) ≤
      √C / (1 - γ) * √(∑ x, μ x * (g x - policyBellman M γ σ g x) ^ 2) := by
  have h1γ : 0 < 1 - γ := by linarith
  set hP := transitionMatrix_mem_rowStochastic hM σ
  have hV : ∀ s, policyValue M γ hM hγ0 hγ1 σ s - g s =
      (∑ x, visitation hP hγ0 hγ1 s x * (policyBellman M γ σ g x - g x)) / (1 - γ) := fun s => by
    have h := congrFun (policyValue_sub_eq_mrpValue_residual hM hγ0 hγ1 σ g) s
    have h2 := sum_visitation_mul hP hγ0 hγ1 (policyBellman M γ σ g - g) s
    simp only [Pi.sub_apply] at h h2
    rw [h, h2]
    field_simp
  have hJ : ∀ s, (∑ x, visitation hP hγ0 hγ1 s x * (policyBellman M γ σ g x - g x)) ^ 2 ≤
      ∑ x, visitation hP hγ0 hγ1 s x * (policyBellman M γ σ g x - g x) ^ 2 := fun s => by
    have h := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le (t := Finset.univ)
      (w := fun x => visitation hP hγ0 hγ1 s x) (p := fun x => policyBellman M γ σ g x - g x)
      (fun x _ => visitation_nonneg hP hγ0 hγ1 s x) (sum_visitation hP hγ0 hγ1 s)
      (fun x _ => Set.mem_univ _)
    simpa only [smul_eq_mul] using h
  have hX : ∑ s, ν s * (policyValue M γ hM hγ0 hγ1 σ s - g s) ^ 2 ≤
      C / (1 - γ) ^ 2 * ∑ x, μ x * (g x - policyBellman M γ σ g x) ^ 2 := by
    calc _ = (∑ s, ν s * (∑ x, visitation hP hγ0 hγ1 s x *
          (policyBellman M γ σ g x - g x)) ^ 2) / (1 - γ) ^ 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [hV, div_pow]
          ring
      _ ≤ (∑ s, ν s * ∑ x, visitation hP hγ0 hγ1 s x *
          (policyBellman M γ σ g x - g x) ^ 2) / (1 - γ) ^ 2 := by
          gcongr with s
          · exact hν s
          · exact hJ s
      _ = (∑ x, (∑ s, ν s * visitation hP hγ0 hγ1 s x) *
          (policyBellman M γ σ g x - g x) ^ 2) / (1 - γ) ^ 2 := by
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (∑ x, C * μ x * (policyBellman M γ σ g x - g x) ^ 2) / (1 - γ) ^ 2 := by
          gcongr with x
          exact hC x
      _ = _ := by
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => by ring
  calc _ ≤ √(C / (1 - γ) ^ 2 * ∑ x, μ x * (g x - policyBellman M γ σ g x) ^ 2) :=
        Real.sqrt_le_sqrt hX
    _ = _ := by
        rw [Real.sqrt_mul' _ (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)),
          Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq h1γ.le]

omit [DecidableEq S] in
/-- **What the auxiliary-function loss measures.** Let $M$ be a Markov decision process with
finitely many states, real rewards and transition probabilities $P(x, a, y)$ that are nonnegative
and sum to $1$ over $y$, let $\gamma$ be real and $\sigma$ a deterministic policy, with reward
$r(x) = r(x, \sigma(x))$ and Bellman operator
$(Tf)(x) = r(x) + \gamma \sum_y P(x, \sigma(x), y) f(y)$. Let $\mu$ be a real function on the
states, $\|g - u\|^2 = \sum_x \mu(x) (g(x) - u(x))^2$, and, for real functions $f$ and $h$ on the
states,
$$\ell_{f,h}(x, y) = \bigl(f(x) - r(x) - \gamma f(y)\bigr)^2 - \bigl(h(x) - r(x) - \gamma
f(y)\bigr)^2, \qquad L(f, h) = \sum_x \sum_y \mu(x) P(x, \sigma(x), y) \ell_{f,h}(x, y),$$
the expectation of $\ell_{f,h}(X, Y)$ when $X$ has law $\mu$ and $Y$ law $P(X, \sigma(X), \cdot)$.
Then:

1. $L(f, h) = \|f - Tf\|^2 - \|h - Tf\|^2$ for all $f$ and $h$;
2. $L(f, Tf) = \|f - Tf\|^2$ for every $f$; if $\mu \ge 0$, then $L(f, h) \le \|f - Tf\|^2$ for
   all $f$ and $h$;
3. if $\mu \ge 0$, $F$ is a linear subspace, $f \in F$, and $h_0 \in F$ is a projection of $Tf$
   on $F$ ($\sum_x \mu(x) ((Tf)(x) - h_0(x)) g(x) = 0$ for every $g \in F$), then
   $L(f, h_0) = \|f - h_0\|^2$ and $L(f, h) \le \|f - h_0\|^2$ for every $h \in F$.

Source: A. Antos, Cs. Szepesvári and R. Munos, *Learning near-optimal policies with
Bellman-residual minimization based fitted policy iteration and a single sample path*, Machine
Learning 71(1), 89–129, 2008 (read in the authors' manuscript of 46 pages, whose pages are
cited): the loss is their equation (5) (p. 12), item 1 is the computation in the proof of their
Lemma 1 (pp. 13–14), item 2 is the decomposition after their equation (6) (p. 12), and item 3 is
their Proposition 2 (p. 16), here for state values, one next state per sampled state and a law
$\mu$ that may vanish. -/
theorem auxiliaryBellmanLoss_spec (hM : M.Stochastic) (σ : S → A) (μ : S → ℝ) :
    let ℓ := fun (f h : S → ℝ) (x y : S) =>
      (f x - M.reward x (σ x) - γ * f y) ^ 2 - (h x - M.reward x (σ x) - γ * f y) ^ 2
    let L := fun (f h : S → ℝ) => ∑ x, ∑ y, μ x * M.prob x (σ x) y * ℓ f h x y
    let d := fun (g u : S → ℝ) => ∑ x, μ x * (g x - u x) ^ 2
    (∀ f h, L f h = d f (policyBellman M γ σ f) - d h (policyBellman M γ σ f)) ∧
    (∀ f, L f (policyBellman M γ σ f) = d f (policyBellman M γ σ f)) ∧
    ((∀ x, 0 ≤ μ x) →
      (∀ f h, L f h ≤ d f (policyBellman M γ σ f)) ∧
      ∀ (F : Submodule ℝ (S → ℝ)) (f h₀ : S → ℝ), f ∈ F → h₀ ∈ F →
        (∀ g ∈ F, ∑ x, μ x * (policyBellman M γ σ f x - h₀ x) * g x = 0) →
        L f h₀ = d f h₀ ∧ ∀ h ∈ F, L f h ≤ d f h₀) := by
  intro ℓ L d
  have hid : ∀ f h, L f h = d f (policyBellman M γ σ f) - d h (policyBellman M γ σ f) := by
    intro f h
    have hx : ∀ x, ∑ y, M.prob x (σ x) y * ℓ f h x y =
        (f x - policyBellman M γ σ f x) ^ 2 - (h x - policyBellman M γ σ f x) ^ 2 := by
      intro x
      have hrow := hM.2 x (σ x)
      have e : ∀ y, M.prob x (σ x) y * ℓ f h x y = (f x - h x) *
          ((f x + h x - 2 * M.reward x (σ x)) * M.prob x (σ x) y -
            2 * γ * (M.prob x (σ x) y * f y)) := fun y => by
        simp only [ℓ]
        ring
      rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hrow]
      simp only [policyBellman, qValue]
      ring
    simp only [L, d, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_sub, ← hx x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hd0 : ∀ g, d g g = 0 := fun g => by simp [d]
  refine ⟨hid, fun f => by rw [hid, hd0, sub_zero], fun hμ => ⟨fun f h => ?_, ?_⟩⟩
  · rw [hid]
    have : 0 ≤ d h (policyBellman M γ σ f) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
    linarith
  · intro F f h₀ hf hh₀ horth
    -- Pythagoras: `‖g - Tf‖² = ‖g - h₀‖² + ‖h₀ - Tf‖²` for `g ∈ F`
    have hpyth : ∀ g ∈ F, d g (policyBellman M γ σ f) =
        d g h₀ + d h₀ (policyBellman M γ σ f) := by
      intro g hg
      have h0 := horth (g - h₀) (F.sub_mem hg hh₀)
      simp only [d, ← Finset.sum_add_distrib]
      simp only [Pi.sub_apply] at h0
      have e : ∀ x, μ x * (g x - policyBellman M γ σ f x) ^ 2 =
          μ x * (g x - h₀ x) ^ 2 + μ x * (h₀ x - policyBellman M γ σ f x) ^ 2 -
            2 * (μ x * (policyBellman M γ σ f x - h₀ x) * (g x - h₀ x)) := fun x => by ring
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_sub_distrib, ← Finset.mul_sum, h0,
        mul_zero, sub_zero]
    refine ⟨?_, fun h hh => ?_⟩
    · rw [hid, hpyth f hf, add_sub_cancel_right]
    · rw [hid, hpyth f hf, hpyth h hh]
      have : 0 ≤ d h h₀ := Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
      linarith

/-- **Bellman residual minimisation from single samples over a finite class.** Let $M$ be a Markov
decision process with finitely many states, real rewards and transition probabilities
$P(x, a, y)$ that are nonnegative and sum to $1$ over $y$, let $0 \le \gamma < 1$ and $\sigma$ a
deterministic policy, with reward $r(x) = r(x, \sigma(x))$, Bellman operator
$(Tf)(x) = r(x) + \gamma \sum_y P(x, \sigma(x), y) f(y)$ and value $V^\sigma$. Let $\mu$ be a real
function on the states, $\|g - u\|^2 = \sum_x \mu(x) (g(x) - u(x))^2$, and $(f_j)_{j \in J}$ a
finite family of real functions on the states with $|f_k(x) - r(x) - \gamma f_j(y)| \le B$ for all
$j, k, x, y$. For $j, k \in J$ let
$\ell_{j,k}(x, y) = (f_j(x) - r(x) - \gamma f_j(y))^2 - (f_k(x) - r(x) - \gamma f_j(y))^2$. Let
$(X_i, Y_i)$, $i = 1, \dots, N$, be independent random pairs of states with
$\Pr(X_i = x, Y_i = y) = \mu(x) P(x, \sigma(x), y)$, and write
$\hat L_{j,k} = \frac1N \sum_i \ell_{j,k}(X_i, Y_i)$. For every $\varepsilon \ge 0$ there is a
measurable event of probability at least $1 - 2 |J|^2 \exp(-N \varepsilon^2 / (2 B^4))$ on which
every $\hat k \in J$ minimising $\max_k \hat L_{\cdot,k}$ (that is, for all $j$ and $k$ there is
$k'$ with $\hat L_{\hat k,k} \le \hat L_{j,k'}$) satisfies, for all $j$ and $k$,
$$\|f_{\hat k} - Tf_{\hat k}\|^2 \le \|f_j - Tf_j\|^2 + \|f_k - Tf_{\hat k}\|^2 + 2\varepsilon,$$
and, for every nonnegative function $\nu$ on the states and real number $C$ with
$(1 - \gamma) \sum_{t \ge 0} \gamma^t (\nu (P^\sigma)^t)(x) \le C \mu(x)$ for every state $x$,
where $P^\sigma(s, s') = P(s, \sigma(s), s')$,
$$\Bigl(\sum_s \nu(s) \bigl(V^\sigma(s) - f_{\hat k}(s)\bigr)^2\Bigr)^{1/2} \le
\frac{\sqrt C}{1 - \gamma} \bigl(\|f_j - Tf_j\|^2 + \|f_k - Tf_{\hat k}\|^2 +
2\varepsilon\bigr)^{1/2}.$$

Source: derived here. Background: A. Antos, Cs. Szepesvári and R. Munos, *Learning near-optimal
policies with Bellman-residual minimization based fitted policy iteration and a single sample
path*, Machine Learning 71(1), 89–129, 2008, Theorem 4 (read in the authors' manuscript, p. 22),
for a single sample path, action values and classes of finite pseudo-dimension. -/
theorem auxiliaryBellmanResidual_finiteClass [MeasurableSpace S] [MeasurableSingletonClass S]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (σ : S → A) (μ : S → ℝ) {J : Type*}
    [Fintype J] (f : J → S → ℝ) {B : ℝ}
    (hB : ∀ j k x y, |f k x - M.reward x (σ x) - γ * f j y| ≤ B) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {Z : Fin N → Ω → S × S}
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (hlaw : ∀ i x y, P.real (Z i ⁻¹' {(x, y)}) = μ x * M.prob x (σ x) y) :
    let ℓ := fun (j k : J) (z : S × S) =>
      (f j z.1 - M.reward z.1 (σ z.1) - γ * f j z.2) ^ 2 -
        (f k z.1 - M.reward z.1 (σ z.1) - γ * f j z.2) ^ 2
    let d := fun (g u : S → ℝ) => ∑ x, μ x * (g x - u x) ^ 2
    ∀ ε : ℝ, 0 ≤ ε → ∃ E : Set Ω, MeasurableSet E ∧
      1 - 2 * Fintype.card J ^ 2 * exp (-(N * ε ^ 2) / (2 * B ^ 4)) ≤ P.real E ∧
      ∀ ω ∈ E, ∀ khat, (∀ j k, ∃ k', (1 / N : ℝ) * ∑ i, ℓ khat k (Z i ω) ≤
          (1 / N : ℝ) * ∑ i, ℓ j k' (Z i ω)) →
        ∀ j k, d (f khat) (policyBellman M γ σ (f khat)) ≤
            d (f j) (policyBellman M γ σ (f j)) + d (f k) (policyBellman M γ σ (f khat)) +
              2 * ε ∧
          ∀ (ν : S → ℝ) (C : ℝ), (∀ s, 0 ≤ ν s) →
            (∀ x, ∑ s, ν s * visitation (transitionMatrix_mem_rowStochastic hM σ) hγ0 hγ1 s x ≤
              C * μ x) →
            √(∑ s, ν s * (policyValue M γ hM hγ0 hγ1 σ s - f khat s) ^ 2) ≤
              √C / (1 - γ) * √(d (f j) (policyBellman M γ σ (f j)) +
                d (f k) (policyBellman M γ σ (f khat)) + 2 * ε) := by
  intro ℓ d ε hε
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hspec := auxiliaryBellmanLoss_spec (γ := γ) hM σ μ
  -- the expected loss of a pair
  set Lp : J × J → ℝ := fun p =>
    d (f p.1) (policyBellman M γ σ (f p.1)) - d (f p.2) (policyBellman M γ σ (f p.1)) with hLp
  have hmean : ∀ i (p : J × J), ∫ ω, ℓ p.1 p.2 (Z i ω) ∂P = Lp p := fun i p => by
    have h := hspec.1 (f p.1) (f p.2)
    beta_reduce at h
    rw [integral_comp_eq_sum_pair (hZ i), Fintype.sum_prod_type]
    change _ = ∑ x, μ x * (f p.1 x - policyBellman M γ σ (f p.1) x) ^ 2 -
      ∑ x, μ x * (f p.2 x - policyBellman M γ σ (f p.1) x) ^ 2
    rw [← h]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hlaw i x y]
  -- the range of the loss
  have hrange : ∀ j k z, -(B ^ 2) ≤ ℓ j k z ∧ ℓ j k z ≤ B ^ 2 := fun j k z => by
    have ha := hB j j z.1 z.2
    have hb := hB j k z.1 z.2
    have ha2 : (f j z.1 - M.reward z.1 (σ z.1) - γ * f j z.2) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : (f k z.1 - M.reward z.1 (σ z.1) - γ * f j z.2) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    simp only [ℓ]
    constructor <;> nlinarith [sq_nonneg (f j z.1 - M.reward z.1 (σ z.1) - γ * f j z.2),
      sq_nonneg (f k z.1 - M.reward z.1 (σ z.1) - γ * f j z.2)]
  -- the event
  set E : Set Ω := {ω | ∀ p : J × J, 0 < N ∧
    |(1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) - Lp p| < ε} with hE
  have hm : ∀ p : J × J, Measurable fun ω => (1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) := fun p =>
    (Finset.measurable_sum (f := fun i ω => ℓ p.1 p.2 (Z i ω)) Finset.univ
      fun i _ => (Measurable.of_discrete (f := ℓ p.1 p.2)).comp (hZ i)).const_mul _
  have hEm : MeasurableSet E := by
    have : E = ⋂ p : J × J, ({_ω | 0 < N} ∩
        {ω | |(1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) - Lp p| < ε}) := by
      ext ω; simp [hE]
    rw [this]
    exact MeasurableSet.iInter fun p => (MeasurableSet.const _).inter
      (measurableSet_lt (continuous_abs.measurable.comp ((hm p).sub_const _)) measurable_const)
  refine ⟨E, hEm, ?_, fun ω hω khat hkhat j k => ?_⟩
  · -- the probability of the event
    rcases isEmpty_or_nonempty J with hJ | hJ
    · have hEu : E = Set.univ := by ext ω; simp [hE]
      rw [hEu, probReal_univ, Fintype.card_eq_zero, Nat.cast_zero]
      simp
    have hcard : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
    rcases Nat.eq_zero_or_pos N with hN | hN
    · rw [hN]
      simp only [Nat.cast_zero, zero_mul, neg_zero, zero_div, exp_zero, mul_one]
      nlinarith [measureReal_nonneg (μ := P) (s := E)]
    have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hone : ∀ p : J × J, P.real {ω | ε ≤ |(1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) - Lp p|} ≤
        2 * exp (-(N * ε ^ 2) / (2 * B ^ 4)) := by
      intro p
      let Lsh : S × S → ℝ := fun z => ℓ p.1 p.2 z + B ^ 2
      have hind' : iIndepFun (fun i ω => Lsh (Z i ω)) P :=
        hind.comp (fun _ => Lsh) (fun _ => Measurable.of_discrete)
      have hb : ∀ i, ∀ᵐ ω ∂P, Lsh (Z i ω) ∈ Set.Icc 0 (2 * B ^ 2) := fun i =>
        Filter.Eventually.of_forall fun ω => by
          simp only [Lsh, Set.mem_Icc]
          constructor <;> linarith [(hrange p.1 p.2 (Z i ω)).1, (hrange p.1 p.2 (Z i ω)).2]
      have h := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind'
        (fun i => ((Measurable.of_discrete (f := Lsh)).comp (hZ i)).aemeasurable) hb hε
      have hLm : ∀ i, ∫ ω, Lsh (Z i ω) ∂P = Lp p + B ^ 2 := fun i => by
        have hi : Integrable (fun ω => ℓ p.1 p.2 (Z i ω)) P :=
          (Integrable.of_finite (f := ℓ p.1 p.2) (μ := P.map (Z i))).comp_measurable (hZ i)
        simp only [Lsh]
        rw [integral_add hi (integrable_const _), hmean i p, integral_const, probReal_univ,
          one_smul]
      have hset : {ω | ε ≤ |(1 / N : ℝ) * ∑ i, Lsh (Z i ω) -
            (1 / N : ℝ) * ∑ i, ∫ ω, Lsh (Z i ω) ∂P|} =
          {ω | ε ≤ |(1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) - Lp p|} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hLm, Lsh, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr! 2
        field_simp
        ring
      have hexp : -2 * (N : ℝ) * ε ^ 2 / (2 * B ^ 2 - 0) ^ 2 = -(N * ε ^ 2) / (2 * B ^ 4) := by
        ring
      rw [hset, hexp] at h
      exact h
    have hcompl : Eᶜ = ⋃ p : J × J,
        {ω | ε ≤ |(1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) - Lp p|} := by
      ext ω; simp [hE, hN]
    have hc : P.real Eᶜ ≤ 2 * Fintype.card J ^ 2 * exp (-(N * ε ^ 2) / (2 * B ^ 4)) := by
      rw [hcompl]
      calc _ ≤ ∑ p : J × J, P.real {ω | ε ≤ |(1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) - Lp p|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _p : J × J, 2 * exp (-(N * ε ^ 2) / (2 * B ^ 4)) :=
            Finset.sum_le_sum fun p _ => hone p
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
            push_cast
            ring
    rw [measureReal_compl hEm, probReal_univ] at hc
    linarith
  · -- the minimiser
    have hN : 0 < N := (hω (j, k)).1
    have hdev : ∀ p : J × J, |(1 / N : ℝ) * ∑ i, ℓ p.1 p.2 (Z i ω) - Lp p| ≤ ε :=
      fun p => (hω p).2.le
    -- `μ` is nonnegative, being the law of the first coordinate
    have hμ : ∀ x, 0 ≤ μ x := fun x => by
      have h : ∑ y, P.real (Z ⟨0, hN⟩ ⁻¹' {(x, y)}) = μ x := by
        simp only [hlaw, ← Finset.mul_sum, hM.2 x (σ x), mul_one]
      rw [← h]
      exact Finset.sum_nonneg fun y _ => measureReal_nonneg
    have hres : d (f khat) (policyBellman M γ σ (f khat)) ≤
        d (f j) (policyBellman M γ σ (f j)) + d (f k) (policyBellman M γ σ (f khat)) + 2 * ε := by
      obtain ⟨k', hk'⟩ := hkhat j k
      have h1 := abs_le.1 (hdev (khat, k))
      have h2 := abs_le.1 (hdev (j, k'))
      have h4 : Lp (j, k') = d (f j) (policyBellman M γ σ (f j)) -
          d (f k') (policyBellman M γ σ (f j)) := rfl
      have h5 : 0 ≤ d (f k') (policyBellman M γ σ (f j)) :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (sq_nonneg _)
      simp only [hLp] at h1 h2
      linarith
    refine ⟨hres, fun ν C hν hC => ?_⟩
    calc _ ≤ √C / (1 - γ) * √(d (f khat) (policyBellman M γ σ (f khat))) :=
          sqrt_sum_value_sub_sq_le hM hγ0 hγ1 σ hμ hν hC (f khat)
      _ ≤ _ := by
          have h1γ : 0 < 1 - γ := by linarith
          gcongr

end Cslib.Algorithms.Lean.MarkovDecision
