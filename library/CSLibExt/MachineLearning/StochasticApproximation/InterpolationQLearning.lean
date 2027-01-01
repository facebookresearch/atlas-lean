/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.QLearning

/-!
# Q-learning with interpolation weights or state aggregation

Action values are represented on a finite set `I` of base points: `interpQ w θ (s, a)` is the
average `∑ j, w s j * θ (j, a)` of the parameters `θ (j, a)` with weights `w s j ≥ 0` summing to
`1`; state aggregation is the case of weights in `{0, 1}`. `interpProj ρ w Q (j, a)` averages
`Q (·, a)` with the weights `ρ (s, a) * w s j`. The iteration of the composite map
`θ ↦ interpProj ρ w (qBellman M γ (interpQ w θ))` is a `γ`-contraction whose fixed point `θ*`
satisfies `‖interpQ w θ* - Q*‖ ≤ ‖interpQ w (interpProj ρ w Q*) - Q*‖ / (1 - γ)`
(`dist_interpQ_fixedPoint_optimalQ_le`). Q-learning that updates every base point `j` with the
weight `w s j` of the sampled state, with pairs sampled from a fixed law `ρ`, converges almost
surely to `θ*` (`ae_tendsto_interpQLearning`).

## Implementation notes

The convergence is an instance of `Contraction.ae_tendsto_of_contraction` with the steps
`α (j, a) t * m (j, a)`, where `m (j, a) = ∑ s, ρ (s, a) * w s j`. The noise takes finitely many
values given the past, so its contract is checked with conditional Lebesgue expectations and no
integrability of the initial parameters is needed.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.Contraction
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.InterpolationQLearning

variable {S A I : Type*} [Fintype S] [Fintype A] [Fintype I]

-- The action values of the parameters `θ`: `Q_θ (s, a) = ∑ j, w s j * θ (j, a)`.
@[nolint docBlame]
def interpQ (w : S → I → ℝ) (θ : I × A → ℝ) (p : S × A) : ℝ :=
  ∑ j, w p.1 j * θ (j, p.2)

-- The average of `Q (·, a)` with the weights `ρ (s, a) * w s j`.
@[nolint docBlame]
noncomputable def interpProj (ρ : S × A → ℝ) (w : S → I → ℝ) (Q : S × A → ℝ) (q : I × A) : ℝ :=
  (∑ s, ρ (s, q.2) * w s q.1 * Q (s, q.2)) / ∑ s, ρ (s, q.2) * w s q.1

/-! ### The averaging maps -/

section Averaging

variable {w : S → I → ℝ} {ρ : S × A → ℝ}

omit [Fintype S] [Fintype A] in
-- Weighted averages of values bounded by `K` are bounded by `K`.
private theorem abs_interpQ_le (hw0 : ∀ s j, 0 ≤ w s j) (hw1 : ∀ s, ∑ j, w s j = 1)
    {θ : I × A → ℝ} {K : ℝ} (h : ∀ q, |θ q| ≤ K) (p : S × A) : |interpQ w θ p| ≤ K := by
  unfold interpQ
  calc |∑ j, w p.1 j * θ (j, p.2)| ≤ ∑ j, w p.1 j * K := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw0 _ _)]
        exact mul_le_mul_of_nonneg_left (h _) (hw0 _ _)
    _ = K := by rw [← sum_mul, hw1, one_mul]

omit [Fintype A] [Fintype I] in
-- Weighted averages of values bounded by `K ≥ 0` are bounded by `K`.
private theorem abs_interpProj_le (hρ : ∀ q, 0 ≤ ρ q) (hw0 : ∀ s j, 0 ≤ w s j)
    {Q : S × A → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ p, |Q p| ≤ K) (q : I × A) :
    |interpProj ρ w Q q| ≤ K := by
  unfold interpProj
  have hm : 0 ≤ ∑ s, ρ (s, q.2) * w s q.1 :=
    sum_nonneg fun s _ => mul_nonneg (hρ _) (hw0 _ _)
  rcases hm.eq_or_lt with hm0 | hmpos
  · rw [← hm0, div_zero, abs_zero]
    exact hK
  rw [abs_div, abs_of_pos hmpos, div_le_iff₀ hmpos]
  calc |∑ s, ρ (s, q.2) * w s q.1 * Q (s, q.2)| ≤ ∑ s, ρ (s, q.2) * w s q.1 * K := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => ?_)
        rw [abs_mul, abs_of_nonneg (mul_nonneg (hρ _) (hw0 _ _))]
        exact mul_le_mul_of_nonneg_left (h _) (mul_nonneg (hρ _) (hw0 _ _))
    _ = K * ∑ s, ρ (s, q.2) * w s q.1 := by rw [← sum_mul, mul_comm]

omit [Fintype S] [Fintype A] in
-- `interpQ` is linear.
private theorem interpQ_sub (θ θ' : I × A → ℝ) :
    interpQ (A := A) w θ - interpQ w θ' = interpQ w (θ - θ') := by
  funext p
  simp only [interpQ, Pi.sub_apply, mul_sub, sum_sub_distrib]

omit [Fintype A] [Fintype I] in
-- `interpProj` is linear.
private theorem interpProj_sub (Q Q' : S × A → ℝ) :
    interpProj (I := I) ρ w Q - interpProj ρ w Q' = interpProj ρ w (Q - Q') := by
  funext q
  simp only [interpProj, Pi.sub_apply, mul_sub, sum_sub_distrib, sub_div]

-- `interpQ` does not increase distances.
private theorem dist_interpQ_le (hw0 : ∀ s j, 0 ≤ w s j) (hw1 : ∀ s, ∑ j, w s j = 1)
    (θ θ' : I × A → ℝ) : dist (interpQ (A := A) w θ) (interpQ w θ') ≤ dist θ θ' := by
  rw [dist_pi_le_iff dist_nonneg]
  intro p
  rw [Real.dist_eq, ← Pi.sub_apply, interpQ_sub]
  exact abs_interpQ_le hw0 hw1 (fun q => by
    rw [Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist _ _ _) p

-- `interpProj` does not increase distances.
private theorem dist_interpProj_le (hρ : ∀ q, 0 ≤ ρ q) (hw0 : ∀ s j, 0 ≤ w s j)
    (Q Q' : S × A → ℝ) : dist (interpProj (I := I) ρ w Q) (interpProj ρ w Q') ≤ dist Q Q' := by
  rw [dist_pi_le_iff dist_nonneg]
  intro q
  rw [Real.dist_eq, ← Pi.sub_apply, interpProj_sub]
  exact abs_interpProj_le hρ hw0 dist_nonneg
    (fun p => by rw [Pi.sub_apply, ← Real.dist_eq]; exact dist_le_pi_dist _ _ _) q

end Averaging

/-! ### The limit -/

section Limit

variable [Nonempty A] {M : MDP S A ℝ} {γ : ℝ} {w : S → I → ℝ} {ρ : S × A → ℝ}

-- The composite map is a `γ`-contraction.
private theorem dist_interpBellman_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hρ : ∀ p, 0 ≤ ρ p) (hw0 : ∀ s j, 0 ≤ w s j) (hw1 : ∀ s, ∑ j, w s j = 1) (θ θ' : I × A → ℝ) :
    dist (interpProj ρ w (qBellman M γ (interpQ w θ)))
      (interpProj ρ w (qBellman M γ (interpQ w θ'))) ≤ γ * dist θ θ' := by
  have hq := (qBellman_contracting hM hγ0 hγ1).2.dist_le_mul (interpQ w θ) (interpQ w θ')
  rw [Real.coe_toNNReal _ hγ0] at hq
  exact (dist_interpProj_le hρ hw0 _ _).trans (hq.trans
    (mul_le_mul_of_nonneg_left (dist_interpQ_le hw0 hw1 θ θ') hγ0))

/-- **Q-learning with interpolation weights: the limit.** Let $S$ be a finite set of states and
$A$ a finite nonempty set of actions, with rewards $r(s, a)$, transition probabilities
$p(s, a, y)$ and a discount $0 \le \gamma < 1$, and let $Q^*$ be the optimal action values, the
fixed point of $T$, $(TQ)(s, a) = r(s, a) + \gamma \sum_y p(s, a, y) \max_b Q(y, b)$. Let $I$ be a
finite set, $w(s, j) \ge 0$ weights with $\sum_j w(s, j) = 1$ for every state $s$, and
$\rho(s, a) \ge 0$. For $\theta : I \times A \to \mathbb R$ let
$Q_\theta(s, a) = \sum_j w(s, j)\, \theta(j, a)$; for $Q : S \times A \to \mathbb R$ let
$$(\Pi Q)(j, a) = \frac{\sum_s \rho(s, a) w(s, j) Q(s, a)}{m(j, a)}, \qquad
  m(j, a) = \sum_s \rho(s, a) w(s, j),$$
with $x / 0 = 0$; and let $F(\theta) = \Pi T Q_\theta$. Write $\|\cdot\|$ for the maximum norm.
Then:

1. $\|F(\theta) - F(\theta')\| \le \gamma \|\theta - \theta'\|$ for all $\theta, \theta'$;
2. $F$ has exactly one fixed point $\theta^*$;
3. $\|Q_{\theta^*} - Q^*\| \le \|Q_{\Pi Q^*} - Q^*\| / (1 - \gamma)$;
4. if $S$ is nonempty, $m(j, a) > 0$ for all $j$ and $a$, and $|Q^*(s, a) - Q^*(s', a)| \le e$
   whenever $w(s, j) > 0$ and $w(s', j) > 0$ for some $j$, then
   $\|Q_{\theta^*} - Q^*\| \le e / (1 - \gamma)$.

Source: derived here. Background: [Cs. Szepesvári and W. D. Smart, *Interpolation-based
Q-learning*, Proceedings of the 21st International Conference on Machine Learning,
2004][szepesvari2004interpolation], read: Sections 3 to 6. -/
theorem dist_interpQ_fixedPoint_optimalQ_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw0 : ∀ s j, 0 ≤ w s j) (hw1 : ∀ s, ∑ j, w s j = 1) (hρ : ∀ p, 0 ≤ ρ p) :
    (∀ θ θ' : I × A → ℝ, dist (interpProj ρ w (qBellman M γ (interpQ w θ)))
      (interpProj ρ w (qBellman M γ (interpQ w θ'))) ≤ γ * dist θ θ') ∧
    (∃! θ : I × A → ℝ, interpProj ρ w (qBellman M γ (interpQ w θ)) = θ) ∧
    ∀ θ : I × A → ℝ, interpProj ρ w (qBellman M γ (interpQ w θ)) = θ →
      dist (interpQ w θ) (optimalQ M γ hM hγ0 hγ1) ≤
        dist (interpQ w (interpProj ρ w (optimalQ M γ hM hγ0 hγ1))) (optimalQ M γ hM hγ0 hγ1) /
          (1 - γ) ∧
      (Nonempty S → (∀ j a, 0 < ∑ s, ρ (s, a) * w s j) → ∀ e : ℝ,
        (∀ s s' a j, 0 < w s j → 0 < w s' j →
          |optimalQ M γ hM hγ0 hγ1 (s, a) - optimalQ M γ hM hγ0 hγ1 (s', a)| ≤ e) →
        dist (interpQ w θ) (optimalQ M γ hM hγ0 hγ1) ≤ e / (1 - γ)) := by
  set Φ := fun θ : I × A → ℝ => interpProj ρ w (qBellman M γ (interpQ w θ))
  set Qs := optimalQ M γ hM hγ0 hγ1
  have hcontr := dist_interpBellman_le hM hγ0 hγ1 hρ hw0 hw1 (I := I)
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨hcontr, ?_, fun θ hθ => ?_⟩
  · -- the fixed point, by the contraction principle
    have hK : γ.toNNReal < 1 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hγ0, NNReal.coe_one]
      exact hγ1
    have hc : ContractingWith γ.toNNReal Φ :=
      ⟨hK, LipschitzWith.of_dist_le_mul fun θ θ' => by
        rw [Real.coe_toNNReal _ hγ0]; exact hcontr θ θ'⟩
    exact ⟨ContractingWith.fixedPoint Φ hc, ContractingWith.fixedPoint_isFixedPt hc,
      fun θ hθ => ContractingWith.fixedPoint_unique hc hθ⟩
  -- the error of the fixed point
  have hmain : dist (interpQ w θ) Qs ≤ dist (interpQ w (interpProj ρ w Qs)) Qs / (1 - γ) := by
    have hfix : qBellman M γ Qs = Qs := qBellman_optimalQ hM hγ0 hγ1
    have h1 : dist (interpQ w θ) (interpQ w (interpProj ρ w Qs)) ≤ γ * dist (interpQ w θ) Qs := by
      calc dist (interpQ w θ) (interpQ w (interpProj ρ w Qs))
          = dist (interpQ w (Φ θ)) (interpQ w (interpProj ρ w (qBellman M γ Qs))) := by
            rw [hfix]; simp only [Φ, hθ]
        _ ≤ dist (Φ θ) (interpProj ρ w (qBellman M γ Qs)) := dist_interpQ_le hw0 hw1 _ _
        _ ≤ dist (qBellman M γ (interpQ w θ)) (qBellman M γ Qs) := dist_interpProj_le hρ hw0 _ _
        _ ≤ γ * dist (interpQ w θ) Qs := by
            have hq := (qBellman_contracting hM hγ0 hγ1).2.dist_le_mul (interpQ w θ) Qs
            rwa [Real.coe_toNNReal _ hγ0] at hq
    have h2 := dist_triangle (interpQ w θ) (interpQ w (interpProj ρ w Qs)) Qs
    rw [le_div_iff₀ h1γ]
    linarith
  refine ⟨hmain, fun hS hm e he => hmain.trans (div_le_div_of_nonneg_right ?_ h1γ.le)⟩
  -- the averaging error of `Q*` is at most the oscillation `e`
  have he0 : 0 ≤ e := by
    obtain ⟨s₀⟩ := hS
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := w s₀)
      (by rw [hw1]; exact one_ne_zero)
    have := he s₀ s₀ a₀ j (lt_of_le_of_ne (hw0 _ _) (Ne.symm hj))
      (lt_of_le_of_ne (hw0 _ _) (Ne.symm hj))
    simpa using this
  rw [dist_pi_le_iff he0]
  rintro ⟨s, a⟩
  rw [Real.dist_eq]
  have e1 : interpQ w (interpProj ρ w Qs) (s, a) - Qs (s, a) =
      ∑ j, w s j * (interpProj ρ w Qs (j, a) - Qs (s, a)) := by
    simp only [interpQ, mul_sub, sum_sub_distrib, ← sum_mul, hw1, one_mul]
  rw [e1]
  calc |∑ j, w s j * (interpProj ρ w Qs (j, a) - Qs (s, a))| ≤ ∑ j, w s j * e := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (hw0 _ _)]
        rcases (hw0 s j).eq_or_lt with hz | hpos
        · rw [← hz, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hw0 _ _)
        have hmj := hm j a
        have e2 : interpProj ρ w Qs (j, a) - Qs (s, a) =
            (∑ s', ρ (s', a) * w s' j * (Qs (s', a) - Qs (s, a))) /
              ∑ s', ρ (s', a) * w s' j := by
          simp only [interpProj, mul_sub, sum_sub_distrib, ← sum_mul]
          field_simp
        rw [e2, abs_div, abs_of_pos hmj, div_le_iff₀ hmj]
        calc |∑ s', ρ (s', a) * w s' j * (Qs (s', a) - Qs (s, a))|
            ≤ ∑ s', ρ (s', a) * w s' j * e := by
              refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s' _ => ?_)
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hρ _) (hw0 _ _))]
              rcases (hw0 s' j).eq_or_lt with hz' | hpos'
              · rw [← hz', mul_zero, zero_mul, zero_mul]
              exact mul_le_mul_of_nonneg_left (he s' s a j hpos' hpos)
                (mul_nonneg (hρ _) (hw0 _ _))
          _ = e * ∑ s', ρ (s', a) * w s' j := by rw [← sum_mul, mul_comm]
    _ = e := by rw [← sum_mul, hw1, one_mul]

end Limit

/-! ### Finitely many outcomes given the past -/

section Outcomes

variable {Ω O : Type*} [Fintype O] [MeasurableSpace O] [MeasurableSingletonClass O]
  {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}

omit [Fintype S] [Fintype A] [Fintype I] [Fintype O] in
-- Evaluating measurable functions at a measurable finite-valued variable is measurable.
private theorem measurable_apply_of_finite [Finite O] {m : MeasurableSpace Ω} {f : Ω → O → ℝ}
    (hf : ∀ o, Measurable[m] fun ω => f ω o) {X : Ω → O} (hX : Measurable[m] X) :
    Measurable[m] fun ω => f ω (X ω) := by
  classical
  have := Fintype.ofFinite O
  have e : (fun ω => f ω (X ω)) = fun ω => ∑ o, if X ω = o then f ω o else 0 := by
    funext ω
    rw [sum_ite_eq]
    simp
  rw [e]
  exact Finset.measurable_sum _ fun o _ =>
    Measurable.ite (hX (measurableSet_singleton o)) (hf o) measurable_const

omit [Fintype S] [Fintype A] [Fintype I] in
-- A conditional law with constant probabilities `q` has `q ≥ 0` and `∑ q = 1`.
private theorem nonneg_sum_eq_one_of_condLaw {t : ℕ} {X : Ω → O} (hX : Measurable[ℱ (t + 1)] X)
    {q : O → ℝ}
    (hlaw : ∀ o, μ[{ω | X ω = o}.indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ => q o) :
    (∀ o, 0 ≤ q o) ∧ ∑ o, q o = 1 := by
  classical
  have hX0 : Measurable[m0] X := hX.mono (ℱ.le (t + 1)) le_rfl
  have hset : ∀ o, MeasurableSet[m0] {ω | X ω = o} := fun o => hX0 (measurableSet_singleton o)
  have hint : ∀ o, Integrable ({ω | X ω = o}.indicator (fun _ => (1 : ℝ))) μ := fun o =>
    (integrable_const (1 : ℝ)).indicator (hset o)
  refine ⟨fun o => ?_, ?_⟩
  · have h0 : 0 ≤ᵐ[μ] μ[{ω | X ω = o}.indicator (fun _ => (1 : ℝ)) | ℱ t] :=
      condExp_nonneg (Filter.Eventually.of_forall fun ω =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    obtain ⟨ω, h1, h2⟩ := (h0.and (hlaw o)).exists
    rw [Pi.zero_apply, h2] at h1
    exact h1
  · have hsum : (∑ o, {ω | X ω = o}.indicator (fun _ => (1 : ℝ))) = fun _ => (1 : ℝ) := by
      funext ω
      rw [Finset.sum_apply, Finset.sum_eq_single (X ω)]
      · simp
      · intro o _ ho
        have : ω ∉ {ω | X ω = o} := fun h => ho h.symm
        simp [this]
      · simp
    have h1 : μ[fun _ => (1 : ℝ) | ℱ t] = fun _ => (1 : ℝ) := condExp_const (ℱ.le t) 1
    have h2 := condExp_finsetSum (μ := μ) (s := univ) (fun o _ => hint o) (ℱ t)
    rw [hsum, h1] at h2
    have hall : ∀ᵐ ω ∂μ, ∀ o, μ[{ω | X ω = o}.indicator (fun _ => (1 : ℝ)) | ℱ t] ω = q o :=
      ae_all_iff.2 hlaw
    obtain ⟨ω, h3, h4⟩ := (h2.and hall).exists
    rw [Finset.sum_apply] at h3
    simp only [h4] at h3
    exact h3.symm

omit [Fintype S] [Fintype A] [Fintype I] in
-- A noise that takes the value `u o` on the outcome `o` of a variable with a conditional law
-- `q` is centred if `∑ o, q o * u o = 0`, with any envelope bounding the values `u o ^ 2`.
private theorem isCenteredNoise_of_condLaw {t : ℕ} {X : Ω → O} (hX : Measurable[ℱ (t + 1)] X)
    {q : O → ℝ} (hq0 : ∀ o, 0 ≤ q o)
    (hlaw : ∀ o, μ[{ω | X ω = o}.indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ => q o)
    {u : O → Ω → ℝ} (hu : ∀ o, Measurable[ℱ t] (u o)) (hzero : ∀ ω, ∑ o, q o * u o ω = 0)
    {B : Ω → ℝ} (hB : Measurable[ℱ t] B) (hbound : ∀ o ω, u o ω ^ 2 ≤ B ω) :
    IsCenteredNoise (ℱ t) μ (fun ω => u (X ω) ω) B := by
  classical
  have hm : ℱ t ≤ m0 := ℱ.le t
  have hm1 : ℱ (t + 1) ≤ m0 := ℱ.le (t + 1)
  let E : O → Set Ω := fun o => {ω | X ω = o}
  have hE : ∀ o, MeasurableSet[ℱ (t + 1)] (E o) := fun o => hX (measurableSet_singleton o)
  -- the conditional probabilities of the outcomes
  have hprob : ∀ o, μ⁻[(E o).indicator (fun _ => (1 : ℝ≥0∞)) | ℱ t] =ᵐ[μ]
      fun _ => ENNReal.ofReal (q o) := by
    intro o
    have h1 : (E o).indicator (fun _ => (1 : ℝ≥0∞)) =
        fun ω => ENNReal.ofReal ((E o).indicator (fun _ => (1 : ℝ)) ω) := by
      funext ω
      by_cases hω : ω ∈ E o <;> simp [hω]
    rw [h1]
    refine (condLExp_ofReal (ℱ t) ((integrable_const (1 : ℝ)).indicator (hm1 _ (hE o)))
      (Filter.Eventually.of_forall fun ω =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) ω)).trans ?_
    filter_upwards [hlaw o] with ω hω
    rw [hω]
  -- the conditional expectation of `ofReal (g (u (X)))`
  have hcond : ∀ g : ℝ → ℝ, Measurable g →
      μ⁻[fun ω => ENNReal.ofReal (g (u (X ω) ω)) | ℱ t] =ᵐ[μ]
        fun ω => ∑ o, ENNReal.ofReal (g (u o ω)) * ENNReal.ofReal (q o) := by
    intro g hg
    have hsum : (fun ω => ENNReal.ofReal (g (u (X ω) ω))) =
        ∑ o, (fun ω => ENNReal.ofReal (g (u o ω))) * (E o).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      rw [Finset.sum_apply, Finset.sum_eq_single (X ω)]
      · simp [E]
      · intro o _ ho
        have : ω ∉ E o := fun h => ho h.symm
        simp [this]
      · simp
    rw [hsum]
    have hmeas : ∀ o, AEMeasurable[m0] ((fun ω => ENNReal.ofReal (g (u o ω))) *
        (E o).indicator (fun _ => (1 : ℝ≥0∞))) μ := fun o =>
      (((ENNReal.measurable_ofReal.comp (hg.comp (hu o))).mono hm le_rfl).mul
        ((measurable_const.indicator (hE o)).mono hm1 le_rfl)).aemeasurable
    refine (condLExp_finsetSum (ℱ t) _ hmeas).trans ?_
    have hterm : ∀ o, μ⁻[(fun ω => ENNReal.ofReal (g (u o ω))) *
        (E o).indicator (fun _ => (1 : ℝ≥0∞)) | ℱ t] =ᵐ[μ]
          fun ω => ENNReal.ofReal (g (u o ω)) * ENNReal.ofReal (q o) := by
      intro o
      refine (condLExp_mul_of_measurable_left (ENNReal.measurable_ofReal.comp (hg.comp (hu o)))
        ((measurable_const.indicator (hE o)).mono hm1 le_rfl).aemeasurable).trans ?_
      filter_upwards [hprob o] with ω hω
      simp only [Pi.mul_apply, hω, Function.comp_apply]
    have hall : ∀ᵐ ω ∂μ, ∀ o, μ⁻[(fun ω => ENNReal.ofReal (g (u o ω))) *
        (E o).indicator (fun _ => (1 : ℝ≥0∞)) | ℱ t] ω =
          ENNReal.ofReal (g (u o ω)) * ENNReal.ofReal (q o) :=
      ae_all_iff.2 hterm
    filter_upwards [hall] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun o _ => hω o
  refine ⟨?_, ?_⟩
  · -- the conditional second moment
    have heq : μ⁻[fun ω => ENNReal.ofReal (B ω) | ℱ t] = fun ω => ENNReal.ofReal (B ω) :=
      condLExp_eq_self hm μ (ENNReal.measurable_ofReal.comp hB)
    refine (condLExp_mono (Filter.Eventually.of_forall fun ω =>
      ENNReal.ofReal_le_ofReal (hbound (X ω) ω))).trans ?_
    rw [heq]
  · -- the positive and negative parts have the same conditional expectation
    have hp := hcond id measurable_id
    have hn := hcond (fun x => -x) measurable_neg
    simp only [id] at hp hn
    refine hp.trans (Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_) hn.symm)
    have hx : ∀ (o : O) (r : ℝ), ENNReal.ofReal r * ENNReal.ofReal (q o) =
        ENNReal.ofReal (max (q o * r) 0) := fun o r => by
      rw [mul_comm, ← ENNReal.ofReal_mul (hq0 o)]
      rcases le_total 0 (q o * r) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    simp only [hx]
    rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => le_max_right _ _,
      ← ENNReal.ofReal_sum_of_nonneg fun o _ => le_max_right _ _]
    congr 1
    have e : ∀ o, max (q o * -u o ω) 0 = max (q o * u o ω) 0 - q o * u o ω := fun o => by
      rw [mul_neg]
      rcases le_total 0 (q o * u o ω) with h' | h'
      · rw [max_eq_right (by linarith), max_eq_left h']
        ring
      · rw [max_eq_left (by linarith), max_eq_right h']
        ring
    simp only [e, Finset.sum_sub_distrib, hzero ω, sub_zero]

end Outcomes

/-! ### Convergence -/

section Convergence

variable [Nonempty A] [DecidableEq A] {M : MDP S A ℝ} {γ : ℝ} {w : S → I → ℝ} {ρ : S × A → ℝ}

omit [Fintype S] [Fintype I] [DecidableEq A] in
-- The largest action value is bounded by a bound on the action values.
private theorem abs_qMax_le {Q : S × A → ℝ} {K : ℝ} (h : ∀ p, |Q p| ≤ K) (y : S) :
    |qMax Q y| ≤ K := by
  obtain ⟨b⟩ := (inferInstance : Nonempty A)
  rw [abs_le]
  constructor
  · exact (neg_le_of_abs_le (h (y, b))).trans (le_sup' (fun b => Q (y, b)) (mem_univ b))
  · exact sup'_le _ _ fun b _ => (le_abs_self _).trans (h (y, b))

omit [Fintype S] [Fintype A] [Nonempty A] [DecidableEq A] in
-- `interpQ` is continuous.
private theorem continuous_interpQ : Continuous (interpQ (A := A) (I := I) w) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)

omit [Fintype S] [DecidableEq A] in
-- The largest interpolated action value is continuous in the parameters.
private theorem continuous_qMax_interpQ (y : S) :
    Continuous fun θ : I × A → ℝ => qMax (interpQ w θ) y := by
  have h : Continuous fun Q : S × A → ℝ => qMax Q y :=
    Continuous.finset_sup'_apply univ_nonempty fun b _ => continuous_apply (y, b)
  exact h.comp continuous_interpQ

omit [DecidableEq A] in
-- The composite map is continuous.
private theorem continuous_interpBellman :
    Continuous fun θ : I × A → ℝ => interpProj ρ w (qBellman M γ (interpQ w θ)) := by
  have h1 : Continuous (interpProj (I := I) ρ w) := continuous_pi fun q =>
    (continuous_finsetSum _ fun s _ => continuous_const.mul (continuous_apply (s, q.2))).div_const _
  exact h1.comp ((continuous_qBellman M γ).comp continuous_interpQ)

-- The value of the noise of the component `q` when the parameters are `θ` and the sampled
-- triple (state, action, next state) is `o`.
private noncomputable def noiseValue (M : MDP S A ℝ) (γ : ℝ) (ρ : S × A → ℝ) (w : S → I → ℝ)
    (q : I × A) (θ : I × A → ℝ) (o : S × A × S) : ℝ :=
  (if q.2 = o.2.1 then (1 / ∑ s, ρ (s, q.2) * w s q.1) * w o.1 q.1 *
    (M.reward o.1 q.2 + γ * qMax (interpQ w θ) o.2.2 - θ q) else 0) -
    (interpProj ρ w (qBellman M γ (interpQ w θ)) q - θ q)

-- The noise value is continuous in the parameters.
private theorem continuous_noiseValue (q : I × A) (o : S × A × S) :
    Continuous fun θ : I × A → ℝ => noiseValue M γ ρ w q θ o := by
  unfold noiseValue
  refine Continuous.sub ?_ (((continuous_apply q).comp continuous_interpBellman).sub
    (continuous_apply q))
  split_ifs
  · exact continuous_const.mul ((continuous_const.add (continuous_const.mul
      (continuous_qMax_interpQ o.2.2))).sub (continuous_apply q))
  · exact continuous_const

-- The noise has mean `0` under the law of the sampled triple.
private theorem sum_mul_noiseValue (hM : M.Stochastic) (hρ1 : ∑ p, ρ p = 1) (q : I × A)
    (hm : 0 < ∑ s, ρ (s, q.2) * w s q.1) (θ : I × A → ℝ) :
    ∑ o : S × A × S, ρ (o.1, o.2.1) * M.prob o.1 o.2.1 o.2.2 * noiseValue M γ ρ w q θ o = 0 := by
  obtain ⟨j, a⟩ := q
  set m := ∑ s, ρ (s, a) * w s j
  set c := interpProj ρ w (qBellman M γ (interpQ w θ)) (j, a) - θ (j, a)
  have hP : ∑ o : S × A × S, ρ (o.1, o.2.1) * M.prob o.1 o.2.1 o.2.2 = 1 := by
    rw [← hρ1, Fintype.sum_prod_type, Fintype.sum_prod_type (f := fun p : S × A => ρ p)]
    refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    simp only
    rw [← mul_sum, hM.2 s b, mul_one]
  have hfirst : ∑ o : S × A × S, ρ (o.1, o.2.1) * M.prob o.1 o.2.1 o.2.2 *
      (if a = o.2.1 then (1 / m) * w o.1 j *
        (M.reward o.1 a + γ * qMax (interpQ w θ) o.2.2 - θ (j, a)) else 0) = c := by
    have hrow : ∀ s, ∑ p : A × S, ρ (s, p.1) * M.prob s p.1 p.2 *
        (if a = p.1 then (1 / m) * w s j *
          (M.reward s a + γ * qMax (interpQ w θ) p.2 - θ (j, a)) else 0) =
        ∑ y, ρ (s, a) * M.prob s a y * ((1 / m) * w s j *
          (M.reward s a + γ * qMax (interpQ w θ) y - θ (j, a))) := fun s => by
      rw [Fintype.sum_prod_type, sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun s _ => hrow s).trans ?_
    have e : ∀ s, ∑ y, ρ (s, a) * M.prob s a y * ((1 / m) * w s j *
        (M.reward s a + γ * qMax (interpQ w θ) y - θ (j, a))) =
        (1 / m) * (ρ (s, a) * w s j * qBellman M γ (interpQ w θ) (s, a)) -
          (1 / m) * (ρ (s, a) * w s j) * θ (j, a) := fun s => by
      have hqb : qBellman M γ (interpQ w θ) (s, a) = M.reward s a +
          γ * ∑ y, M.prob s a y * qMax (interpQ w θ) y := rfl
      rw [hqb]
      have hp := hM.2 s a
      calc ∑ y, ρ (s, a) * M.prob s a y * ((1 / m) * w s j *
            (M.reward s a + γ * qMax (interpQ w θ) y - θ (j, a)))
          = (1 / m) * (ρ (s, a) * w s j) * ((∑ y, M.prob s a y) * M.reward s a +
              γ * ∑ y, M.prob s a y * qMax (interpQ w θ) y -
                (∑ y, M.prob s a y) * θ (j, a)) := by
            simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum, sum_mul]
            refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;>
              exact sum_congr rfl fun y _ => by ring
        _ = _ := by rw [hp]; ring
    rw [sum_congr rfl fun s _ => e s, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum]
    simp only [c, interpProj]
    have hm' : (∑ x, ρ (x, a) * w x j) ≠ 0 := hm.ne'
    field_simp
    rfl
  have hn : ∀ o : S × A × S, noiseValue M γ ρ w (j, a) θ o =
      (if a = o.2.1 then (1 / m) * w o.1 j *
        (M.reward o.1 a + γ * qMax (interpQ w θ) o.2.2 - θ (j, a)) else 0) - c := fun o => rfl
  rw [sum_congr rfl fun o _ => by rw [hn o], sum_congr rfl fun o _ => mul_sub _ _ _,
    sum_sub_distrib, hfirst, ← sum_mul, hP, one_mul, sub_self]

-- A bound on the noise in terms of the maximum norm of the parameters.
private theorem abs_noiseValue_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw0 : ∀ s j, 0 ≤ w s j) (hw1 : ∀ s, ∑ j, w s j = 1) (hρ : ∀ p, 0 ≤ ρ p)
    (hm : ∀ q : I × A, 0 < ∑ s, ρ (s, q.2) * w s q.1) (q : I × A) (θ : I × A → ℝ)
    (o : S × A × S) :
    |noiseValue M γ ρ w q θ o| ≤
      ((∑ q' : I × A, 1 / ∑ s, ρ (s, q'.2) * w s q'.1) + 1) *
        ((∑ p : S × A, |M.reward p.1 p.2|) + 2 * weightedMaxNorm (fun _ => 1) θ) := by
  set N := weightedMaxNorm (fun _ => 1) θ
  set R := ∑ p : S × A, |M.reward p.1 p.2|
  set M1 := ∑ q' : I × A, 1 / ∑ s, ρ (s, q'.2) * w s q'.1
  have hN0 : 0 ≤ N := weightedMaxNorm_nonneg (fun _ => one_pos) θ
  have hθ : ∀ q', |θ q'| ≤ N := fun q' => by
    simpa using abs_le_mul_weightedMaxNorm (fun _ => one_pos) θ q'
  have hR : ∀ p : S × A, |M.reward p.1 p.2| ≤ R := fun p =>
    single_le_sum (f := fun p : S × A => |M.reward p.1 p.2|) (fun _ _ => abs_nonneg _)
      (mem_univ p)
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
  have hQ := abs_interpQ_le hw0 hw1 hθ
  have hmax := abs_qMax_le hQ
  have hT : ∀ p, |qBellman M γ (interpQ w θ) p| ≤ R + γ * N := fun p => by
    obtain ⟨s, a⟩ := p
    have hqb : qBellman M γ (interpQ w θ) (s, a) = M.reward s a +
        γ * ∑ y, M.prob s a y * qMax (interpQ w θ) y := rfl
    rw [hqb]
    refine (abs_add_le _ _).trans (add_le_add (hR (s, a)) ?_)
    rw [abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc |∑ y, M.prob s a y * qMax (interpQ w θ) y| ≤ ∑ y, M.prob s a y * N := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
          rw [abs_mul, abs_of_nonneg (hM.1 _ _ _)]
          exact mul_le_mul_of_nonneg_left (hmax y) (hM.1 _ _ _)
      _ = N := by rw [← sum_mul, hM.2, one_mul]
  have hΦ := abs_interpProj_le (K := R + γ * N) hρ hw0 (by positivity) hT q
  have hw1' : w o.1 q.1 ≤ 1 := by
    rw [← hw1 o.1]
    exact single_le_sum (f := fun j => w o.1 j) (fun _ _ => hw0 _ _) (mem_univ _)
  have hm1 : 1 / ∑ s, ρ (s, q.2) * w s q.1 ≤ M1 :=
    single_le_sum (f := fun q' : I × A => 1 / ∑ s, ρ (s, q'.2) * w s q'.1)
      (fun q' _ => (one_div_pos.2 (hm q')).le) (mem_univ q)
  have hM10 : 0 ≤ M1 := sum_nonneg fun q' _ => (one_div_pos.2 (hm q')).le
  have hγ1' : γ ≤ 1 := hγ1.le
  have hite : |(if q.2 = o.2.1 then (1 / ∑ s, ρ (s, q.2) * w s q.1) * w o.1 q.1 *
      (M.reward o.1 q.2 + γ * qMax (interpQ w θ) o.2.2 - θ q) else 0)| ≤ M1 * (R + 2 * N) := by
    split_ifs
    · rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 (hm q)), abs_of_nonneg (hw0 _ _)]
      have h1 : |M.reward o.1 q.2 + γ * qMax (interpQ w θ) o.2.2 - θ q| ≤ R + 2 * N := by
        have := abs_sub (M.reward o.1 q.2 + γ * qMax (interpQ w θ) o.2.2) (θ q)
        have := abs_add_le (M.reward o.1 q.2) (γ * qMax (interpQ w θ) o.2.2)
        have h3 : |γ * qMax (interpQ w θ) o.2.2| ≤ N := by
          rw [abs_mul, abs_of_nonneg hγ0]
          nlinarith [hmax o.2.2, abs_nonneg (qMax (interpQ w θ) o.2.2)]
        linarith [hR (o.1, q.2), hθ q]
      have h2 : 0 ≤ |M.reward o.1 q.2 + γ * qMax (interpQ w θ) o.2.2 - θ q| := abs_nonneg _
      have h4 : 0 ≤ 1 / ∑ s, ρ (s, q.2) * w s q.1 := (one_div_pos.2 (hm q)).le
      calc 1 / (∑ s, ρ (s, q.2) * w s q.1) * w o.1 q.1 *
            |M.reward o.1 q.2 + γ * qMax (interpQ w θ) o.2.2 - θ q|
          ≤ M1 * 1 * (R + 2 * N) :=
            mul_le_mul (mul_le_mul hm1 hw1' (hw0 _ _) hM10) h1 h2 (by positivity)
        _ = M1 * (R + 2 * N) := by ring
    · rw [abs_zero]
      positivity
  unfold noiseValue
  have := abs_sub (if q.2 = o.2.1 then (1 / ∑ s, ρ (s, q.2) * w s q.1) * w o.1 q.1 *
      (M.reward o.1 q.2 + γ * qMax (interpQ w θ) o.2.2 - θ q) else 0)
    (interpProj ρ w (qBellman M γ (interpQ w θ)) q - θ q)
  have := abs_sub (interpProj ρ w (qBellman M γ (interpQ w θ)) q) (θ q)
  nlinarith [hθ q]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
  {st : ℕ → Ω → S} {at' : ℕ → Ω → A} {sn : ℕ → Ω → S} {α : I × A → ℕ → Ω → ℝ}
  {θ : ℕ → Ω → I × A → ℝ}

omit [Fintype S] in
-- The parameters are adapted.
private theorem measurable_iter [Finite S]
    (hθ : ∀ t ω j a, θ (t + 1) ω (j, a) = if a = at' t ω then
      θ t ω (j, a) + α (j, a) t ω * w (st t ω) j *
        (M.reward (st t ω) a + γ * qMax (interpQ w (θ t ω)) (sn t ω) - θ t ω (j, a))
      else θ t ω (j, a))
    (hθ0 : Measurable[ℱ 0] (θ 0)) (hst : ∀ t, Measurable[ℱ (t + 1)] (st t))
    (hat : ∀ t, Measurable[ℱ (t + 1)] (at' t)) (hsn : ∀ t, Measurable[ℱ (t + 1)] (sn t))
    (hα : ∀ q t, Measurable[ℱ t] (α q t)) : ∀ t, Measurable[ℱ t] (θ t)
  | 0 => hθ0
  | t + 1 => by
    have ih := measurable_iter hθ hθ0 hst hat hsn hα t
    have hle := ℱ.mono (Nat.le_succ t)
    have hθt : ∀ q, Measurable[ℱ (t + 1)] fun ω => θ t ω q := fun q =>
      ((measurable_pi_apply q).comp ih).mono hle le_rfl
    refine @Measurable.of_eval Ω (I × A) (fun _ => ℝ) (ℱ (t + 1)) _ _ fun q => ?_
    obtain ⟨j, a⟩ := q
    have hset : MeasurableSet[ℱ (t + 1)] {ω | a = at' t ω} := by
      have h := hat t (measurableSet_singleton a)
      convert h using 1
      ext ω
      simp [eq_comm]
    have hw : Measurable[ℱ (t + 1)] fun ω => w (st t ω) j :=
      measurable_apply_of_finite (f := fun _ s => w s j) (fun _ => measurable_const) (hst t)
    have hr : Measurable[ℱ (t + 1)] fun ω => M.reward (st t ω) a :=
      measurable_apply_of_finite (f := fun _ s => M.reward s a) (fun _ => measurable_const)
        (hst t)
    have hmax : Measurable[ℱ (t + 1)] fun ω => qMax (interpQ w (θ t ω)) (sn t ω) :=
      measurable_apply_of_finite (fun y => ((continuous_qMax_interpQ y).measurable.comp ih).mono
        hle le_rfl) (hsn t)
    have heq : (fun ω => θ (t + 1) ω (j, a)) = fun ω => if a = at' t ω then
        θ t ω (j, a) + α (j, a) t ω * w (st t ω) j *
          (M.reward (st t ω) a + γ * qMax (interpQ w (θ t ω)) (sn t ω) - θ t ω (j, a))
        else θ t ω (j, a) := funext fun ω => hθ t ω j a
    change Measurable[ℱ (t + 1)] fun ω => θ (t + 1) ω (j, a)
    rw [heq]
    exact Measurable.ite hset ((hθt _).add ((((hα _ t).mono hle le_rfl).mul hw).mul
      ((hr.add (measurable_const.mul hmax)).sub (hθt _)))) (hθt _)


/-- **Q-learning with interpolation weights converges.** Let $S$ be a finite set of states and
$A$ a finite nonempty set of actions, with rewards $r(s, a)$, transition probabilities
$p(s, a, y)$ and a discount $0 \le \gamma < 1$; write
$(TQ)(s, a) = r(s, a) + \gamma \sum_y p(s, a, y) \max_b Q(y, b)$. Let $I$ be a finite set and
$w(s, j) \ge 0$ weights with $\sum_j w(s, j) = 1$ for every state $s$; for
$\theta : I \times A \to \mathbb R$ let $Q_\theta(s, a) = \sum_j w(s, j)\, \theta(j, a)$.

On a probability space with a filtration $(\mathcal F_t)_{t \in \mathbb N}$, let $\theta_0$ and
the steps $\alpha_t(j, a)$ be $\mathcal F_t$-measurable, and let the sampled state $s_t$, action
$a_t$ and next state $s'_t$ be $\mathcal F_{t+1}$-measurable, with
$$P(s_t = s, a_t = a, s'_t = y \mid \mathcal F_t) = \rho(s, a)\, p(s, a, y)$$
for a fixed function $\rho$ on $S \times A$ with $m(j, a) = \sum_s \rho(s, a) w(s, j) > 0$ for
all $j$ and $a$. The parameters are updated by
$$\theta_{t+1}(j, a_t) = \theta_t(j, a_t) + \alpha_t(j, a_t)\, w(s_t, j)
  \bigl(r(s_t, a_t) + \gamma \max_b Q_{\theta_t}(s'_t, b) - \theta_t(j, a_t)\bigr)$$
for every $j$, the other components being unchanged. Assume that almost surely
$0 \le \alpha_t(j, a) \le 1$, $\sum_t \alpha_t(j, a) = \infty$ and
$\sum_{t < n} \alpha_t(j, a)^2 \le C$ for all $j$, $a$ and $n$, for a constant $C$. Let
$\theta^*$ satisfy $\theta^*(j, a) = \frac{1}{m(j, a)} \sum_s \rho(s, a) w(s, j)
(T Q_{\theta^*})(s, a)$ for all $j$ and $a$. Then $\theta_t \to \theta^*$ almost surely.

Source: derived here. Background: [Cs. Szepesvári and W. D. Smart, *Interpolation-based
Q-learning*, Proceedings of the 21st International Conference on Machine Learning,
2004][szepesvari2004interpolation], read: Sections 3 to 6. -/
theorem ae_tendsto_interpQLearning {μ : Measure Ω} [IsProbabilityMeasure μ] {C : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hw0 : ∀ s j, 0 ≤ w s j) (hw1 : ∀ s, ∑ j, w s j = 1)
    (hm : ∀ j a, 0 < ∑ s, ρ (s, a) * w s j)
    (hθ : ∀ t ω j a, θ (t + 1) ω (j, a) = if a = at' t ω then
      θ t ω (j, a) + α (j, a) t ω * w (st t ω) j *
        (M.reward (st t ω) a + γ * qMax (interpQ w (θ t ω)) (sn t ω) - θ t ω (j, a))
      else θ t ω (j, a))
    (hθ0 : Measurable[ℱ 0] (θ 0)) (hst : ∀ t, Measurable[ℱ (t + 1)] (st t))
    (hat : ∀ t, Measurable[ℱ (t + 1)] (at' t)) (hsn : ∀ t, Measurable[ℱ (t + 1)] (sn t))
    (hα : ∀ q t, Measurable[ℱ t] (α q t))
    (hlaw : ∀ t s a y, μ[{ω | st t ω = s ∧ at' t ω = a ∧ sn t ω = y}.indicator
      (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ] fun _ => ρ (s, a) * M.prob s a y)
    (hα01 : ∀ᵐ ω ∂μ, ∀ q t, α q t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ q, Tendsto (fun n => ∑ t ∈ range n, α q t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ q n, ∑ t ∈ range n, α q t ω ^ 2 ≤ C)
    {θstar : I × A → ℝ} (hθstar : interpProj ρ w (qBellman M γ (interpQ w θstar)) = θstar) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => θ t ω) atTop (𝓝 θstar) := by
  set m : I × A → ℝ := fun q => ∑ s, ρ (s, q.2) * w s q.1 with hmdef
  have hm' : ∀ q, 0 < m q := fun q => hm q.1 q.2
  -- the sampled triple and its law
  set X : ℕ → Ω → S × A × S := fun t ω => (st t ω, at' t ω, sn t ω) with hXdef
  have hX : ∀ t, Measurable[ℱ (t + 1)] (X t) := fun t => (hst t).prodMk ((hat t).prodMk (hsn t))
  set P : S × A × S → ℝ := fun o => ρ (o.1, o.2.1) * M.prob o.1 o.2.1 o.2.2 with hPdef
  have hlawX : ∀ t o, μ[{ω | X t ω = o}.indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ]
      fun _ => P o := fun t o => by
    have hset : {ω | X t ω = o} = {ω | st t ω = o.1 ∧ at' t ω = o.2.1 ∧ sn t ω = o.2.2} := by
      ext ω
      simp [X, Prod.ext_iff]
    rw [hset]
    exact hlaw t o.1 o.2.1 o.2.2
  obtain ⟨hP0, hP1⟩ := nonneg_sum_eq_one_of_condLaw (hX 0) (hlawX 0)
  have hρ : ∀ p, 0 ≤ ρ p := fun p => by
    have e : ρ p = ∑ y, P (p.1, p.2, y) := by
      simp only [P, ← mul_sum, hM.2 p.1 p.2, mul_one]
    rw [e]
    exact sum_nonneg fun y _ => hP0 _
  have hρ1 : ∑ p, ρ p = 1 := by
    rw [← hP1, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    simp only [P, ← mul_sum, hM.2 s b, mul_one]
  have hm1 : ∀ q, m q ≤ 1 := fun q => by
    calc m q ≤ ∑ s, ρ (s, q.2) := sum_le_sum fun s _ => by
          have hws : w s q.1 ≤ 1 := by
            rw [← hw1 s]
            exact single_le_sum (f := fun j => w s j) (fun _ _ => hw0 _ _) (mem_univ _)
          nlinarith [hρ (s, q.2), hw0 s q.1]
      _ ≤ ∑ p, ρ p := by
          rw [Fintype.sum_prod_type_right]
          exact single_le_sum (f := fun a => ∑ s, ρ (s, a)) (fun a _ => sum_nonneg fun s _ =>
            hρ _) (mem_univ q.2)
      _ = 1 := hρ1
  -- the iteration in the form of `ae_tendsto_of_contraction`
  have hθm := measurable_iter hθ hθ0 hst hat hsn hα
  set Φ := fun θ' : I × A → ℝ => interpProj ρ w (qBellman M γ (interpQ w θ'))
  set αN : I × A → ℕ → Ω → ℝ := fun q t ω => α q t ω * m q
  set wN : I × A → ℕ → Ω → ℝ := fun q t ω => noiseValue M γ ρ w q (θ t ω) (X t ω)
  set R := ∑ p : S × A, |M.reward p.1 p.2|
  set M1 := ∑ q' : I × A, 1 / ∑ s, ρ (s, q'.2) * w s q'.1
  have hasync : IsAsyncIteration Φ αN wN (fun _ _ t _ => t) θ := by
    intro t ω q
    have hdel : delayedState θ (fun _ _ t _ => t) q t ω = θ t ω := rfl
    rw [hdel]
    obtain ⟨j, a⟩ := q
    rw [hθ t ω j a]
    have hmq : m (j, a) ≠ 0 := (hm' (j, a)).ne'
    simp only [αN, wN, noiseValue, X]
    split_ifs with h
    · simp only [m] at hmq ⊢
      field_simp
      ring
    · ring
  refine ae_tendsto_of_contraction (A := 2 * (M1 + 1) ^ 2 * R ^ 2) (B := 8 * (M1 + 1) ^ 2)
    (C := C) (v := fun _ => 1) hasync (fun _ _ _ _ => le_rfl)
    (ae_of_all _ fun _ _ _ => tendsto_id) hθ0.stronglyMeasurable ?_ ?_
    (fun _ _ _ => measurable_const) continuous_interpBellman.measurable ?_ ?_ ?_ ?_
    (fun _ => one_pos) hγ0 hγ1 ?_
  · -- the noise is measurable
    intro q t
    exact (measurable_apply_of_finite (fun o => ((continuous_noiseValue q o).measurable.comp
      (hθm t)).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (hX t)).stronglyMeasurable
  · -- the steps are adapted
    intro q t
    exact ((hα q t).mul_const _).stronglyMeasurable
  · -- the noise contract
    intro q t
    refine isCenteredNoise_of_condLaw (hX t) hP0 (hlawX t)
      (fun o => (continuous_noiseValue q o).measurable.comp (hθm t))
      (fun ω => sum_mul_noiseValue hM hρ1 q (hm' q) (θ t ω)) ?_ ?_
    · have hR := (stronglyAdapted_runMax (fun t => (hθm t).stronglyMeasurable) (fun _ => 1) t)
      exact measurable_const.add (measurable_const.mul (hR.measurable.pow_const 2))
    · intro o ω
      have hb := abs_noiseValue_le hM hγ0 hγ1 hw0 hw1 hρ hm' q (θ t ω) o
      have hN0 := weightedMaxNorm_nonneg (fun _ => one_pos) (θ t ω)
      have hNr := weightedMaxNorm_le_runMax (fun _ => 1) (fun s => θ s ω) (le_refl t)
      have hR0 : 0 ≤ R := sum_nonneg fun _ _ => abs_nonneg _
      have hM10 : 0 ≤ M1 := sum_nonneg fun q' _ => (one_div_pos.2 (hm' q')).le
      set N := weightedMaxNorm (fun _ => 1) (θ t ω)
      set K := runMax (fun _ => 1) (fun s => θ s ω) t
      have h1 : noiseValue M γ ρ w q (θ t ω) o ^ 2 ≤ ((M1 + 1) * (R + 2 * N)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have h2 : ((M1 + 1) * (R + 2 * N)) ^ 2 ≤
          2 * (M1 + 1) ^ 2 * R ^ 2 + 8 * (M1 + 1) ^ 2 * N ^ 2 := by
        nlinarith [sq_nonneg (R - 2 * N), sq_nonneg (M1 + 1)]
      have h3 : N ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hN0 hNr 2
      have h4 : 8 * (M1 + 1) ^ 2 * N ^ 2 ≤ 8 * (M1 + 1) ^ 2 * K ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      change noiseValue M γ ρ w q (θ t ω) o ^ 2 ≤
        2 * (M1 + 1) ^ 2 * R ^ 2 + 8 * (M1 + 1) ^ 2 * K ^ 2
      linarith
  · -- the steps lie in `[0, 1]`
    filter_upwards [hα01] with ω hω q t
    have h := hω q t
    exact ⟨mul_nonneg h.1 (hm' q).le, by nlinarith [h.1, h.2, hm' q, hm1 q]⟩
  · -- the steps have divergent sums
    filter_upwards [hα_div] with ω hω q
    have e : (fun n => ∑ t ∈ range n, αN q t ω) = fun n => (∑ t ∈ range n, α q t ω) * m q := by
      funext n
      simp only [αN, sum_mul]
    rw [e]
    exact (hω q).atTop_mul_const (hm' q)
  · -- the squared steps have bounded sums
    filter_upwards [hα_sq] with ω hω q n
    have hC : 0 ≤ C := by simpa using hω q 0
    calc ∑ t ∈ range n, αN q t ω ^ 2 = m q ^ 2 * ∑ t ∈ range n, α q t ω ^ 2 := by
          simp only [αN, mul_pow, mul_sum, mul_comm]
      _ ≤ 1 * C := mul_le_mul (pow_le_one₀ (hm' q).le (hm1 q)) (hω q n)
          (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
      _ = C := one_mul C
  · -- the contraction toward `θstar`
    intro y
    have hc := (dist_interpQ_fixedPoint_optimalQ_le hM hγ0 hγ1 hw0 hw1 hρ).1 y θstar
    rw [hθstar, dist_eq_norm, dist_eq_norm] at hc
    rw [weightedMaxNorm_one_eq_norm, weightedMaxNorm_one_eq_norm]
    exact hc

end Convergence

end Cslib.MachineLearning.StochasticApproximation.InterpolationQLearning
