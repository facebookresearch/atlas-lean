/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChain
import MathlibExt.Analysis.Series.Kronecker
import MathlibExt.Probability.SqMartingaleConvergence
import MathlibExt.Probability.ErgodicMarkovChain
import MathlibExt.Probability.MarkovChain.AbelResolvent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Empirical occupation frequencies of finite irreducible chains

The difference between a next-state indicator and its one-step prediction is a bounded martingale
difference. Its average vanishes almost surely. Thus every limit point of the empirical law is
stationary, and uniqueness identifies the limit without assuming aperiodicity.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped Topology
open MathlibExt.Probability.AbelResolvent

namespace MathlibExt.Probability.FiniteMarkovChain

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M : ℕ} {ℱ : Filtration ℕ m}
local notation "S" => Fin (M + 1)
variable {X : ℕ → Ω → Fin (M + 1)} {P : StochasticMatrix M}

/-- **Averages of bounded martingale differences tend to zero almost surely.** Let $(\Omega, P)$ be
a probability space with a filtration $(\mathcal F_k)_{k \ge 0}$, let $K$ be a real number, and let
$e_0, e_1, \dots$ be real random variables such that, for every $k$, $e_k$ is $\mathcal
F_{k+1}$-measurable, $|e_k| \le K$ almost surely and $E[e_k \mid \mathcal F_k] = 0$ almost surely.
Then, almost surely, $\frac1n \sum_{k < n} e_k \to 0$ as $n \to \infty$.

Source: the statement is a case of the strong laws of large numbers for martingales in P. Hall and
C. C. Heyde, *Martingale Limit Theory and Its Application*, Academic Press, 1980 (not read;
unverified); the proof, by Kronecker's lemma applied to the almost sure convergence of the series
$\sum_k e_k / (k + 1)$, is that of D. Williams, *Probability with Martingales*, Cambridge University
Press, 1991, §12.7 (not read; unverified). -/
theorem ae_tendsto_sum_div_of_condExp_eq_zero {e : ℕ → Ω → ℝ} {K : ℝ}
    (he : ∀ k, StronglyMeasurable[ℱ (k + 1)] (e k)) (hb : ∀ k, ∀ᵐ ω ∂μ, |e k ω| ≤ K)
    (hz : ∀ k, μ[e k | ℱ k] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, e k ω) / n) atTop (𝓝 0) := by
  filter_upwards [ae_exists_tendsto_sum_div_succ ℱ he hb hz] with ω ⟨c, hc⟩
  have h := MetaMathlibExt.tendsto_sum_range_mul_div_of_tendsto (b := fun k : ℕ ↦ (k : ℝ) + 1)
    (fun _ _ h ↦ add_le_add_left (Nat.cast_le.mpr h) _)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) hc
  have hg := (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  simp only [inv_one, inv_div] at hg
  have h' := h.mul hg
  rw [zero_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hterm (k : ℕ) : ((k : ℝ) + 1) * (e k ω / ((k : ℝ) + 1)) = e k ω := by
    field_simp
  simp_rw [hterm]
  field_simp

private lemma innovation_average (hX : IsFiniteMarkovChain X P ℱ μ) (y : S) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (P.prob (X k ω) y -
      (if X (k + 1) ω = y then 1 else 0))) / n) atTop (𝓝 0) := by
  let F (k : ℕ) (ω : Ω) : ℝ := if X (k + 1) ω = y then 1 else 0
  let G (k : ℕ) (ω : Ω) := P.prob (X k ω) y
  have hmF (k) : StronglyMeasurable[ℱ (k + 1)] (F k) := by
    change StronglyMeasurable[ℱ (k + 1)] ((fun s : S ↦ if s = y then (1 : ℝ) else 0) ∘ X (k + 1))
    exact ((measurable_of_finite _).comp (hX.adapted (k + 1))).stronglyMeasurable
  have hmG (k) : StronglyMeasurable[ℱ k] (G k) := by
    change StronglyMeasurable[ℱ k] ((fun s : S ↦ P.prob s y) ∘ X k)
    exact ((measurable_of_finite _).comp (hX.adapted k)).stronglyMeasurable
  have hP1 (x : S) : P.prob x y ≤ 1 := (single_le_sum (fun z _ ↦ P.nonneg x z)
    (mem_univ y)).trans_eq (P.row_sum x)
  have hF (k) : Integrable (F k) μ := Integrable.of_bound
    ((hmF k).mono (ℱ.le _)).aestronglyMeasurable 1 <| ae_of_all _ fun ω ↦ by
      by_cases h : X (k + 1) ω = y <;> simp [F, h]
  have hG (k) : Integrable (G k) μ := Integrable.of_bound
    ((hmG k).mono (ℱ.le _)).aestronglyMeasurable 1 <| ae_of_all _ fun ω ↦ by
      simpa [G, Real.norm_eq_abs, abs_of_nonneg (P.nonneg _ _)] using hP1 (X k ω)
  let e (k : ℕ) := G k - F k
  have he (k) : StronglyMeasurable[ℱ (k + 1)] (e k) :=
    ((hmG k).mono (ℱ.mono k.le_succ)).sub (hmF k)
  have hb (k) : ∀ᵐ ω ∂μ, |e k ω| ≤ 1 := ae_of_all _ fun ω ↦ by
    have h0 := P.nonneg (X k ω) y
    have h1 := hP1 (X k ω)
    simp only [e, G, F, Pi.sub_apply, abs_le]; split <;> constructor <;> linarith
  have hz (k) : μ[e k | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hG k) (hF k) (ℱ k), hX.markov_prop k y] with ω h h'
    change μ[G k - F k | ℱ k] ω = 0
    rw [h, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) (hmG k) (hG k)]
    exact sub_eq_zero.mpr h'.symm
  exact ae_tendsto_sum_div_of_condExp_eq_zero he hb hz

-- On each path the empirical law is asymptotically invariant: the observed next-state counts
-- differ from the current-state counts only by their two endpoint terms.
private lemma occupation_limit (a : ℕ → S) (π : S → ℝ)
    (huniq : ∀ w : S → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → w ᵥ* P.toMatrix = w → w = π)
    (he : ∀ y, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (P.prob (a k) y -
      (if a (k + 1) = y then 1 else 0))) / n) atTop (𝓝 0)) :
    ∀ y, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, (if a k = y then (1 : ℝ) else 0)) / n)
      atTop (𝓝 (π y)) := by
  let I (k : ℕ) (y : S) : ℝ := if a k = y then 1 else 0
  let p (n : ℕ) (y : S) := (∑ k ∈ range n, I k y) / n
  -- Repeat the empirical row to apply the stochastic-matrix limit criterion.
  let C (n : ℕ) : Matrix S S ℝ := Matrix.of (fun _ ↦ p n)
  have hmem : ∀ᶠ n in atTop, C n ∈ rowStochastic ℝ S := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply mem_rowStochastic_iff_sum.mpr
    have hI (k y) : 0 ≤ I k y := by dsimp [I]; split <;> norm_num
    refine ⟨fun _ j ↦ div_nonneg (sum_nonneg fun k _ ↦ hI k j) (by positivity), ?_⟩
    intro i
    change (∑ j, (∑ k ∈ range n, I k j) / n) = 1
    rw [← sum_div, sum_comm]
    simp [I, hn.ne']
  have hpP (n) (i j : S) : (C n * P.toMatrix) i j = (∑ k ∈ range n, P.prob (a k) j) / n := by
    change ∑ z, ((∑ k ∈ range n, I k z) / n) * P.prob z j = _
    simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    simp [I, ite_mul]
  have hinv : Tendsto (fun n ↦ C n * P.toMatrix - C n) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    have hb : Tendsto (fun n : ℕ ↦ (I n j - I 0 j) / n) atTop (𝓝 0) := by
      apply tendsto_bdd_div_atTop_nhds_zero (b := -1) (B := 1) _ _ tendsto_natCast_atTop_atTop
      all_goals exact Eventually.of_forall fun n ↦ by dsimp [I]; split <;> split <;> norm_num
    have h := (he j).add hb
    rw [add_zero] at h
    refine h.congr fun n ↦ ?_
    change (∑ k ∈ range n, (P.prob (a k) j - I (k + 1) j)) / n + _ =
      (C n * P.toMatrix) i j - p n j
    rw [hpP, ← sum_range_sub (fun k ↦ I k j) n, sum_sub_distrib, sum_sub_distrib]
    dsimp only [p]; ring
  have h := tendsto_of_tendsto_mul_sub huniq hmem hinv
  exact fun y ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h 0) y

/-- **Occupation strong law for a finite irreducible Markov chain.** Let $(X_k)$ be a Markov
chain on a nonempty finite state space with irreducible transition matrix and stationary probability
vector $\pi$. For any initial distribution, on one event of probability one, the fraction of times
$0\le k<n$ at which $X_k=y$ tends to $\pi(y)$ for every state $y$, and for every real function $f$
on the state space, $n^{-1}\sum_{k=0}^{n-1} f(X_k)$ tends to $\sum_y\pi(y)f(y)$.

The proof is derived here.

Sources:
- R. Durrett, *Probability: Theory and Examples*, 5th ed.,
  [Theorem 5.5.11, p. 306](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=314), for the reciprocal mean
  return time, and [Theorem 5.6.1, pp. 310–311](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=318), for the
  visit-frequency limit at a fixed state; credited for the statement.
- D. A. Levin and Y. Peres, with E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
  [Appendix C, Theorem C.1, pp. 390–391](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=406), for any initial
  distribution and each fixed real observable; credited for the statement. The common-event
  formulation for all observables is not stated there. -/
theorem IsFiniteMarkovChain.occupation_strong_law (hX : IsFiniteMarkovChain X P ℱ μ)
    (hirr : P.IsIrreducible) (π : StochasticMatrix.Distribution M) (hπ : P.IsStationary π) :
    ∀ᵐ ω ∂μ, (∀ y, Tendsto (fun n : ℕ ↦
      (∑ k ∈ range n, (if X k ω = y then (1 : ℝ) else 0)) / n) atTop (𝓝 (π.val y))) ∧
      ∀ f : S → ℝ, Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, f (X k ω)) / n) atTop
        (𝓝 (∑ y, π.val y * f y)) := by
  have hP : P.toMatrix ∈ rowStochastic ℝ S := mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  have hr (i : S) : ∃ n, 0 < (P.toMatrix ^ n) i 0 := by
    obtain ⟨n, -, hn⟩ := hirr i 0
    exact ⟨n, by rwa [← P.matPow_eq_pow]⟩
  filter_upwards [ae_all_iff.mpr (innovation_average hX)] with ω he
  have h := occupation_limit (P := P) (X · ω) π.val (fun w _ hw1 hw ↦
    eq_of_vecMul_eq_self_of_reachable hP hr hw hw1 (funext hπ) π.sum_one) he
  refine ⟨h, fun f ↦ ?_⟩
  have hv := tendsto_finsetSum univ fun y _ ↦ (h y).mul_const (f y)
  refine hv.congr fun n ↦ ?_
  simp_rw [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

end MathlibExt.Probability.FiniteMarkovChain
