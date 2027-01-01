/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform sampling identifies the best arms

**Question.** Among $K$ arms whose means are not given, which $m$ have the largest means? Uniform
sampling pulls each arm $n$ times, $nK$ pulls in all, and returns $m$ arms with the largest
empirical sums. How likely is it to return the wrong set?

* `measure_ne_le`: if the rewards are independent and 1-subgaussian around the means, and the $m$
  best arms beat every other arm by at least $\Delta > 0$, then any choice of $m$ arms with the
  largest empirical sums is wrong with probability at most $m(K - m)\,e^{-n\Delta^2/4}$.
* `measure_ne_le_of_le`: so $n \ge 4 \ln(m(K - m)/\delta)/\Delta^2$ pulls of each arm give an
  error probability at most $\delta$.

**Reading.** The number of pulls grows with $\ln(m(K - m))/\Delta^2$ per arm. For $m = 0$ and
$m = K$ the bound is $0$: there is only one set of $m$ arms.

## References

* S. Kalyanakrishnan, A. Tewari, P. Auer and P. Stone, *PAC subset selection in stochastic
  multi-armed bandits*, International Conference on Machine Learning (ICML 2012).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.TopArmsUniformSampling

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

-- A wrong choice of `m` arms puts some other arm above one of the `m` best.
private theorem exists_of_ne {K : ℕ} {T S : Finset (Fin K)} (hcard : S.card = T.card)
    (hne : S ≠ T) : ∃ a ∈ T, a ∉ S ∧ ∃ b ∈ S, b ∉ T := by
  have hTS : ¬ T ⊆ S := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  have hST : ¬ S ⊆ T := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨a, haT, haS⟩ := Finset.not_subset.1 hTS
  obtain ⟨b, hbS, hbT⟩ := Finset.not_subset.1 hST
  exact ⟨a, haT, haS, b, hbS, hbT⟩

-- One arm of the `m` best falls behind one other arm with probability at most
-- `exp (-n Δ ^ 2 / 4)`.
private theorem measure_sum_le_sum [IsProbabilityMeasure P] {K n : ℕ} {X : Fin K → Fin n → Ω → ℝ}
    {μ : Fin K → ℝ}
    (hind : iIndepFun (fun p : Fin K × Fin n => X p.1 p.2) P)
    (hsub : ∀ a j, HasSubgaussianMGF (fun ω => X a j ω - μ a) 1 P) {a b : Fin K} (hab : a ≠ b)
    {Δ : ℝ} (hΔ : 0 < Δ) (hgap : Δ ≤ μ a - μ b) :
    P.real {ω | ∑ j, X a j ω ≤ ∑ j, X b j ω} ≤ Real.exp (-(n * Δ ^ 2 / 4)) := by
  classical
  -- Centred rewards, with the sign `-1` on the arm `a`.
  let σ : Fin K → ℝ := fun c => if c = a then -1 else 1
  let Z : Fin K × Fin n → Ω → ℝ := fun p ω => σ p.1 * (X p.1 p.2 ω - μ p.1)
  have hZind : iIndepFun Z P :=
    hind.comp (fun p x => σ p.1 * (x - μ p.1)) fun p => (measurable_id.sub_const _).const_mul _
  have hZsub : ∀ p ∈ ({a, b} : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (Z p) 1 P := by
    intro p _
    by_cases hp : p.1 = a
    · have : Z p = -fun ω => X p.1 p.2 ω - μ p.1 := by
        funext ω; simp [Z, σ, hp]
      rw [this]
      exact (hsub p.1 p.2).neg
    · have : Z p = fun ω => X p.1 p.2 ω - μ p.1 := by
        funext ω; simp [Z, σ, hp]
      rw [this]
      exact hsub p.1 p.2
  have hε : 0 ≤ (n : ℝ) * Δ := by positivity
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZind hZsub hε
  have hsum : ∀ ω, ∑ p ∈ ({a, b} : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin n)), Z p ω =
      ∑ j, X b j ω - ∑ j, X a j ω + n * (μ a - μ b) := by
    intro ω
    rw [Finset.sum_product, Finset.sum_pair hab]
    simp only [Z, σ]
    simp [Ne.symm hab, Finset.sum_sub_distrib]
    ring
  have hc : ((∑ p ∈ ({a, b} : Finset (Fin K)) ×ˢ (Finset.univ : Finset (Fin n)),
      (1 : NNReal) : NNReal) : ℝ) = 2 * n := by
    simp [Finset.card_product, Finset.card_pair hab]
  rw [hc] at h
  have hexp : -((n : ℝ) * Δ) ^ 2 / (2 * (2 * n)) = -(n * Δ ^ 2 / 4) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      field_simp
      ring
  rw [hexp] at h
  refine le_trans (measureReal_mono (fun ω hω => ?_) ?_) h
  · simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hsum]
    nlinarith [hgap, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · exact measure_ne_top _ _

/-- **If the rewards are independent and 1-subgaussian, and Δ > 0 is a gap between every arm of
the m best and every other arm, then any choice of m arms with the largest empirical sums is wrong
with probability at most m(K − m) exp(−nΔ²/4).** Let $X_{a,j}$, for $K$ arms $a$ and $n$ pulls
$j$ of each arm, be independent rewards such that $X_{a,j} - \mu_a$ is 1-subgaussian; uniform
sampling uses these $nK$ pulls. Let $T$ be a set of $m$ arms with $\mu_a - \mu_b \ge \Delta > 0$
for every $a \in T$ and every $b \notin T$, and let $\hat S$ be any choice of $m$ arms with the
largest empirical sums, ties broken in any way. Then $\hat S \ne T$ with probability at most
$m (K - m) e^{-n\Delta^2/4}$, which is $0$ for $m = 0$ and $m = K$.

Source: S. Kalyanakrishnan, A. Tewari, P. Auer and P. Stone, *PAC subset selection in stochastic
multi-armed bandits*, ICML 2012, for the problem; this bound is derived here. -/
theorem measure_ne_le [IsProbabilityMeasure P] {K n m : ℕ} {X : Fin K → Fin n → Ω → ℝ}
    {μ : Fin K → ℝ} (hind : iIndepFun (fun p : Fin K × Fin n => X p.1 p.2) P)
    (hsub : ∀ a j, HasSubgaussianMGF (fun ω => X a j ω - μ a) 1 P)
    {T : Finset (Fin K)} (hT : T.card = m) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ a ∈ T, ∀ b ∉ T, Δ ≤ μ a - μ b) (Ŝ : Ω → Finset (Fin K))
    (hŜ : ∀ ω, (Ŝ ω).card = m ∧ ∀ a ∈ Ŝ ω, ∀ b ∉ Ŝ ω, ∑ j, X b j ω ≤ ∑ j, X a j ω) :
    P.real {ω | Ŝ ω ≠ T} ≤ m * (K - m) * Real.exp (-(n * Δ ^ 2 / 4)) := by
  classical
  have hsubset : {ω | Ŝ ω ≠ T} ⊆
      ⋃ a ∈ T, ⋃ b ∈ Tᶜ, {ω | ∑ j, X a j ω ≤ ∑ j, X b j ω} := by
    intro ω hω
    obtain ⟨a, haT, haS, b, hbS, hbT⟩ := exists_of_ne ((hŜ ω).1.trans hT.symm) hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_compl]
    exact ⟨a, haT, b, hbT, (hŜ ω).2 b hbS a haS⟩
  have hmK : m ≤ K := hT ▸ (Finset.card_le_univ T).trans (by simp)
  calc P.real {ω | Ŝ ω ≠ T}
      ≤ P.real (⋃ a ∈ T, ⋃ b ∈ Tᶜ, {ω | ∑ j, X a j ω ≤ ∑ j, X b j ω}) :=
        measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ∑ a ∈ T, P.real (⋃ b ∈ Tᶜ, {ω | ∑ j, X a j ω ≤ ∑ j, X b j ω}) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ T, ∑ b ∈ Tᶜ, P.real {ω | ∑ j, X a j ω ≤ ∑ j, X b j ω} :=
        Finset.sum_le_sum fun a _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ a ∈ T, ∑ b ∈ Tᶜ, Real.exp (-(n * Δ ^ 2 / 4)) :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
          measure_sum_le_sum hind hsub (fun h => Finset.mem_compl.1 hb (by rw [← h]; exact ha)) hΔ
            (hgap a ha b (Finset.mem_compl.1 hb))
    _ = m * (K - m) * Real.exp (-(n * Δ ^ 2 / 4)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_compl, Fintype.card_fin, hT,
          nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hmK]
        ring

/-- **For independent 1-subgaussian rewards, a gap Δ > 0 between every arm of the m best and every
other arm, δ > 0 and n ≥ 4 ln(m(K − m)/δ)/Δ² pulls of each arm, any choice of m arms with the
largest empirical sums is wrong with probability at most δ.** Under the hypotheses of the previous
bound, if $\delta > 0$ and $n \ge 4 \ln(m (K - m)/\delta)/\Delta^2$, then the choice is
wrong with probability at most $\delta$.

Source: S. Kalyanakrishnan, A. Tewari, P. Auer and P. Stone, *PAC subset selection in stochastic
multi-armed bandits*, ICML 2012, for the problem; this bound is derived here. -/
theorem measure_ne_le_of_le [IsProbabilityMeasure P] {K n m : ℕ} {X : Fin K → Fin n → Ω → ℝ}
    {μ : Fin K → ℝ} (hind : iIndepFun (fun p : Fin K × Fin n => X p.1 p.2) P)
    (hsub : ∀ a j, HasSubgaussianMGF (fun ω => X a j ω - μ a) 1 P)
    {T : Finset (Fin K)} (hT : T.card = m) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ a ∈ T, ∀ b ∉ T, Δ ≤ μ a - μ b) (Ŝ : Ω → Finset (Fin K))
    (hŜ : ∀ ω, (Ŝ ω).card = m ∧ ∀ a ∈ Ŝ ω, ∀ b ∉ Ŝ ω, ∑ j, X b j ω ≤ ∑ j, X a j ω)
    {δ : ℝ} (hδ : 0 < δ) (hn : 4 * Real.log (m * (K - m) / δ) / Δ ^ 2 ≤ n) :
    P.real {ω | Ŝ ω ≠ T} ≤ δ := by
  classical
  refine (measure_ne_le hind hsub hT hΔ hgap Ŝ hŜ).trans ?_
  have hmK : (m : ℝ) ≤ K := by
    have : m ≤ K := hT ▸ (Finset.card_le_univ T).trans (by simp)
    exact_mod_cast this
  set c : ℝ := m * (K - m)
  have hc0 : 0 ≤ c := mul_nonneg (Nat.cast_nonneg m) (by linarith)
  rcases hc0.eq_or_lt with hc | hc
  · rw [← hc, zero_mul]
    exact hδ.le
  · have hlog : Real.log (c / δ) ≤ n * Δ ^ 2 / 4 := by
      have hΔ2 : 0 < Δ ^ 2 := by positivity
      rw [div_le_iff₀ hΔ2] at hn
      linarith
    calc c * Real.exp (-(n * Δ ^ 2 / 4)) ≤ c * Real.exp (-Real.log (c / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc.le
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
          field_simp

end Cslib.MachineLearning.Bandit.TopArmsUniformSampling
