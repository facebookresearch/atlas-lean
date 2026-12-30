/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.Probability.Moments.Variance

/-!
# Variance, contraction and bias of an evaluation update

An evaluation update estimates the action values `Q_r` of a policy for a reward `r` from random
data: the pairs `y` of a finite set `Y` (in a Markov decision process, the state-action pairs)
form a Markov chain with transition matrix `K` under the policy, and `Q_r` is the value
`mrpValue K r` of the reward `r` with discount `γ`. The data reveal the reward only on a random
set `Z` of pairs, and the update `U_r` is any square integrable random vector that depends on
the reward only through its values on `Z` (it may use the transitions in any way).

* `variance_add_contraction_add_bias_ge`: if the data miss, with probability at least `1 - δ`, a
  set `O` of pairs whose discounted occupancy from `y` is `d_y(O)`, then for one of the two
  rewards `± R 1_O` the mean error of the update is at least `(1 - δ) R d_y(O) / (1 - γ)`; the
  mean error is at most the square root of the total variance of the update, plus a
  contraction term and a bias; so for one of the two rewards the sum of the square root of the
  variance, of `2 R / (1 - γ)` times the contraction rate and of the bias is at least
  `(1 - δ) R d_y(O) / (1 - γ)`.

## References

* [M. Rowland, W. Dabney and R. Munos, *Adaptive Trade-Offs in Off-Policy Learning*, AISTATS 2020
  (read: Section 2 and its proofs in the appendix)][rowland2020adaptive]
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory

namespace Cslib.Algorithms.Lean.MarkovDecision

open Simplex

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

-- The reward `R` on the pairs of `O` and `0` elsewhere.
@[nolint docBlame]
def rewardOn (O : Finset Y) (R : ℝ) : Y → ℝ := fun y ↦ if y ∈ O then R else 0

-- The discounted occupancy `d_y(O) = (1 - γ) ∑_t γ^t Pr(Y_t ∈ O | Y_0 = y)` of the set `O` from
-- the pair `y`, for the chain with transition matrix `K`.
@[nolint docBlame]
noncomputable def occupancyOn {K : Matrix Y Y ℝ} (hK : K ∈ rowStochastic ℝ Y) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (y : Y) (O : Finset Y) : ℝ :=
  ∑ y' ∈ O, visitation hK hγ0 hγ1 y y'

section

variable {K : Matrix Y Y ℝ} (hK : K ∈ rowStochastic ℝ Y) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

include hK hγ0 hγ1 in
-- The value of the reward `R 1_O` is `R d_y(O) / (1 - γ)`.
private theorem mrpValue_rewardOn (O : Finset Y) (R : ℝ) (y : Y) :
    mrpValue K hK hγ0 hγ1 (rewardOn O R) y = R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) := by
  have h := sum_visitation_mul hK hγ0 hγ1 (rewardOn O R) y
  have e : ∑ s, visitation hK hγ0 hγ1 y s * rewardOn O R s =
      R * occupancyOn hK hγ0 hγ1 y O := by
    simp only [rewardOn, mul_ite, mul_zero, sum_ite_mem, univ_inter, occupancyOn, mul_sum]
    exact sum_congr rfl fun s _ ↦ by ring
  rw [e] at h
  rw [eq_div_iff (by linarith)]
  linarith

include hK hγ0 hγ1 in
private theorem occupancyOn_nonneg (y : Y) (O : Finset Y) : 0 ≤ occupancyOn hK hγ0 hγ1 y O :=
  sum_nonneg fun y' _ ↦ visitation_nonneg hK hγ0 hγ1 y y'

omit [Fintype Y] [DecidableEq Y] [IsProbabilityMeasure μ] in
-- A random vector with square integrable coordinates is almost everywhere measurable.
private theorem aemeasurable_of_memLp [Finite Y] {V : Ω → Y → ℝ}
    (hV : ∀ y, MemLp (fun ω ↦ V ω y) 2 μ) : AEMeasurable V μ :=
  have := Fintype.ofFinite Y
  AEMeasurable.of_eval fun y ↦ (hV y).aestronglyMeasurable.aemeasurable

omit [DecidableEq Y] in
-- The sup-norm distance of such a vector to a fixed vector is integrable.
private theorem integrable_norm_sub {V : Ω → Y → ℝ} (hV : ∀ y, MemLp (fun ω ↦ V ω y) 2 μ)
    (v : Y → ℝ) : Integrable (fun ω ↦ ‖V ω - v‖) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ V ω - v) μ :=
    ((aemeasurable_of_memLp hV).sub_const v).aestronglyMeasurable
  refine Integrable.mono' (g := fun ω ↦ ∑ y, |V ω y - v y|) ?_ hm.norm ?_
  · exact integrable_finsetSum _ fun y _ ↦
      (((hV y).integrable one_le_two).sub (integrable_const _)).abs
  · refine ae_of_all _ fun ω ↦ ?_
    rw [norm_norm]
    refine (pi_norm_le_iff_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun y ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact single_le_sum (f := fun y ↦ |V ω y - v y|) (fun _ _ ↦ abs_nonneg _) (mem_univ y)

include hK hγ0 hγ1 in
-- **Item 1.** One of the two rewards `± R 1_O` has mean error at least
-- `(1 - δ) R d_y(O) / (1 - γ)`.
private theorem error_ge {Z : Ω → Set Y} {U : (Y → ℝ) → Ω → Y → ℝ}
    (hloc : ∀ r r' ω, (∀ y ∈ Z ω, r y = r' y) → U r ω = U r' ω)
    (hU : ∀ r y, MemLp (fun ω ↦ U r ω y) 2 μ) {R δ : ℝ} (hR : 0 ≤ R) {O : Finset Y}
    (hδ : μ.real {ω | ∃ y ∈ O, y ∈ Z ω} ≤ δ) (y : Y) :
    (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
        ∫ ω, ‖U (rewardOn O R) ω - mrpValue K hK hγ0 hγ1 (rewardOn O R)‖ ∂μ ∨
      (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
        ∫ ω, ‖U (rewardOn O (-R)) ω -
          mrpValue K hK hγ0 hγ1 (rewardOn O (-R))‖ ∂μ := by
  set rp := rewardOn O R
  set rm := rewardOn O (-R)
  set Qp := mrpValue K hK hγ0 hγ1 rp
  set Qm := mrpValue K hK hγ0 hγ1 rm
  set d := occupancyOn hK hγ0 hγ1 y O
  have hd : 0 ≤ d := occupancyOn_nonneg hK hγ0 hγ1 y O
  have h1γ : 0 < 1 - γ := by linarith
  set c := 2 * (R * d / (1 - γ))
  have hc : 0 ≤ c := by positivity
  set E := {ω | ∃ y ∈ O, y ∈ Z ω}
  set g : Ω → ℝ := fun ω ↦ ‖U rp ω - Qp‖ + ‖U rm ω - Qm‖
  have hip := integrable_norm_sub (hU rp) Qp
  have him := integrable_norm_sub (hU rm) Qm
  have hg_nn : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hgood : ∀ ω, ω ∉ E → c ≤ g ω := by
    intro ω hω
    have heq : U rp ω = U rm ω := hloc rp rm ω fun y' hy' ↦ by
      have : y' ∉ O := fun hO ↦ hω ⟨y', hO, hy'⟩
      simp [rp, rm, rewardOn, this]
    have hQ : |Qp y - Qm y| = c := by
      simp only [Qp, Qm, rp, rm]
      rw [mrpValue_rewardOn, mrpValue_rewardOn]
      rw [show R * d / (1 - γ) - -R * d / (1 - γ) = c by simp only [c]; ring]
      exact abs_of_nonneg hc
    calc c = |Qp y - Qm y| := hQ.symm
      _ ≤ ‖Qp - Qm‖ := by
          rw [← Real.norm_eq_abs, ← Pi.sub_apply]
          exact norm_le_pi_norm (Qp - Qm) y
      _ = ‖(U rm ω - Qm) - (U rp ω - Qp)‖ := by
          rw [heq]
          congr 1
          abel
      _ ≤ ‖U rm ω - Qm‖ + ‖U rp ω - Qp‖ := norm_sub_le _ _
      _ = g ω := add_comm _ _
  have hsub : {ω | g ω < c} ⊆ E := fun ω hω ↦ by
    by_contra h
    exact absurd (hgood ω h) (not_le.2 hω)
  have hmeas : 1 - δ ≤ μ.real {ω | c ≤ g ω} := by
    have h1 : μ.real {ω | g ω < c} ≤ δ := (measureReal_mono hsub).trans hδ
    have hu : (Set.univ : Set Ω) = {ω | c ≤ g ω} ∪ {ω | g ω < c} := by
      ext ω
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      exact le_or_gt c (g ω)
    have h2 : (1 : ℝ) ≤ μ.real {ω | c ≤ g ω} + μ.real {ω | g ω < c} := by
      calc (1 : ℝ) = μ.real Set.univ := by simp
        _ ≤ _ := by rw [hu]; exact measureReal_union_le _ _
    linarith
  have hM := mul_meas_ge_le_integral_of_nonneg hg_nn (hip.add him) c
  have hsum : c * (1 - δ) ≤ ∫ ω, g ω ∂μ := (mul_le_mul_of_nonneg_left hmeas hc).trans hM
  rw [integral_add hip him] at hsum
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have : c * (1 - δ) = 2 * ((1 - δ) * R * d / (1 - γ)) := by
    simp only [c]
    ring
  linarith

omit [DecidableEq Y] in
-- **Item 2.** The mean error is at most the square root of the total variance, plus the
-- contraction term, plus the bias.
private theorem integral_norm_sub_le {V : Ω → Y → ℝ} (hV : ∀ y, MemLp (fun ω ↦ V ω y) 2 μ)
    (Q q Qt : Y → ℝ) {Γ : ℝ} (hΓ : ‖(fun y ↦ ∫ ω, V ω y ∂μ) - Qt‖ ≤ Γ * ‖q - Qt‖) :
    ∫ ω, ‖V ω - Q‖ ∂μ ≤ √(∑ y, variance (fun ω ↦ V ω y) μ) + Γ * ‖q - Qt‖ + ‖Qt - Q‖ := by
  set m : Y → ℝ := fun y ↦ ∫ ω, V ω y ∂μ
  set W := ∑ y, variance (fun ω ↦ V ω y) μ
  have hsq : ∀ y, Integrable (fun ω ↦ (V ω y - m y) ^ 2) μ := fun y ↦
    ((hV y).sub (memLp_const (m y))).integrable_sq
  have hW : W = ∫ ω, ∑ y, (V ω y - m y) ^ 2 ∂μ := by
    rw [integral_finsetSum _ fun y _ ↦ hsq y]
    exact sum_congr rfl fun y _ ↦ variance_eq_integral (hV y).aestronglyMeasurable.aemeasurable
  have hW0 : 0 ≤ W := sum_nonneg fun y _ ↦ variance_nonneg _ _
  have hint : Integrable (fun ω ↦ ∑ y, (V ω y - m y) ^ 2) μ :=
    integrable_finsetSum _ fun y _ ↦ hsq y
  have hpt : ∀ c > 0, ∀ ω, ‖V ω - m‖ ≤ ((∑ y, (V ω y - m y) ^ 2) / c + c) / 2 := by
    intro c hc ω
    have hS : 0 ≤ ∑ y, (V ω y - m y) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h1 : (V ω y - m y) ^ 2 ≤ ∑ y', (V ω y' - m y') ^ 2 :=
      single_le_sum (f := fun y' ↦ (V ω y' - m y') ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ y)
    have key : |V ω y - m y| * (2 * c) ≤ (V ω y - m y) ^ 2 + c ^ 2 := by
      nlinarith [sq_nonneg (|V ω y - m y| - c), sq_abs (V ω y - m y)]
    calc |V ω y - m y| ≤ ((V ω y - m y) ^ 2 + c ^ 2) / (2 * c) := by
          rw [le_div_iff₀ (by positivity)]
          exact key
      _ ≤ ((∑ y', (V ω y' - m y') ^ 2) + c ^ 2) / (2 * c) := by gcongr
      _ = ((∑ y', (V ω y' - m y') ^ 2) / c + c) / 2 := by
          field_simp
  have hbound : ∀ c > 0, ∫ ω, ‖V ω - m‖ ∂μ ≤ (W / c + c) / 2 := by
    intro c hc
    calc ∫ ω, ‖V ω - m‖ ∂μ ≤ ∫ ω, ((∑ y, (V ω y - m y) ^ 2) / c + c) / 2 ∂μ :=
          integral_mono (integrable_norm_sub hV m)
            (((hint.div_const c).add (integrable_const c)).div_const 2) fun ω ↦ hpt c hc ω
      _ = (W / c + c) / 2 := by
          rw [integral_div, integral_add (hint.div_const c) (integrable_const c), integral_div,
            integral_const, ← hW]
          simp
  have hmain : ∫ ω, ‖V ω - m‖ ∂μ ≤ √W := by
    rcases hW0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.sqrt_zero]
      by_contra hcon
      push Not at hcon
      have := hbound _ hcon
      rw [← h0, zero_div, zero_add] at this
      linarith
    · have hs : 0 < √W := Real.sqrt_pos.2 hpos
      have := hbound _ hs
      have e : (W / √W + √W) / 2 = √W := by
        have h2 : √W * √W = W := Real.mul_self_sqrt hW0
        field_simp
        nlinarith [h2]
      rwa [e] at this
  have htri : ∀ ω, ‖V ω - Q‖ ≤ ‖V ω - m‖ + (‖m - Qt‖ + ‖Qt - Q‖) := fun ω ↦
    calc ‖V ω - Q‖ = ‖(V ω - m) + ((m - Qt) + (Qt - Q))‖ := by congr 1; abel
      _ ≤ ‖V ω - m‖ + ‖(m - Qt) + (Qt - Q)‖ := norm_add_le _ _
      _ ≤ ‖V ω - m‖ + (‖m - Qt‖ + ‖Qt - Q‖) := by gcongr; exact norm_add_le _ _
  calc ∫ ω, ‖V ω - Q‖ ∂μ ≤ ∫ ω, (‖V ω - m‖ + (‖m - Qt‖ + ‖Qt - Q‖)) ∂μ :=
        integral_mono (integrable_norm_sub hV Q)
          ((integrable_norm_sub hV m).add (integrable_const _)) htri
    _ = ∫ ω, ‖V ω - m‖ ∂μ + (‖m - Qt‖ + ‖Qt - Q‖) := by
        rw [integral_add (integrable_norm_sub hV m) (integrable_const _), integral_const]
        simp
    _ ≤ √W + Γ * ‖q - Qt‖ + ‖Qt - Q‖ := by linarith



/-- **A local evaluation update whose data miss pairs that the policy visits cannot have small
variance, small contraction rate and small bias at once.** Let $Y$ be a finite set of pairs with a
row-stochastic transition matrix $K$ (in a Markov decision process, the state-action pairs under a
policy $\pi$), let $0 \le \gamma < 1$, and for a reward $r : Y \to \mathbb{R}$ let $Q_r$ be its
value $Q_r = r + \gamma K Q_r$, the action value of $\pi$. For a pair $y$ and a set $O$ of pairs,
$d_y(O)$ is the discounted occupancy $(1 - \gamma) \sum_t \gamma^t \Pr(Y_t \in O \mid Y_0 = y)$ of
$O$ from $y$. Let $(\Omega, \mathbb{P})$ be a probability space, $Z(\omega) \subseteq Y$ the random
set of pairs whose reward is observed, and for every reward $r$ let $U_r$ be a random vector in
$\mathbb{R}^Y$ with square integrable coordinates (the update), which is local: if $r$ and $r'$
agree on $Z(\omega)$, then $U_r(\omega) = U_{r'}(\omega)$. Errors are measured in the norm
$\|v\| = \max_y |v(y)|$, and $\mathrm{Var}\, U_r = \sum_y \mathrm{Var}\, U_r(y)$.

1. Let $R \ge 0$ and let $\mathbb{P}(Z \cap O \ne \emptyset) \le \delta$ (outer probability).
   For $r = R \mathbf{1}_O$ or $r = -R \mathbf{1}_O$,
   $\mathbb{E}\|U_r - Q_r\| \ge (1 - \delta) R\, d_y(O) / (1 - \gamma)$.
2. For every reward $r$, vectors $q$ (the present estimate) and $\tilde Q$ and a number $\Gamma$
   with $\|\mathbb{E} U_r - \tilde Q\| \le \Gamma \|q - \tilde Q\|$ (for instance, $\tilde Q$ the
   fixed point of an operator with contraction rate $\Gamma$ that maps $q$ to
   $\mathbb{E} U_r$), $\mathbb{E}\|U_r - Q_r\| \le \sqrt{\mathrm{Var}\, U_r} +
   \Gamma \|q - \tilde Q\| + \|\tilde Q - Q_r\|$.
3. Under the hypotheses of item 1, let $\|q\|$, $\|\tilde Q_+\|$ and $\|\tilde Q_-\|$ be at
   most $R / (1 - \gamma)$, and let $\Gamma_\pm \ge 0$ and $\tilde Q_\pm$ satisfy the hypothesis
   of item 2 for the rewards $\pm R \mathbf{1}_O$. Then for one of the two rewards,
   $\sqrt{\mathrm{Var}\, U_r} + \frac{2R}{1 - \gamma} \Gamma_r + \|\tilde Q_r - Q_r\| \ge
   (1 - \delta) R\, d_y(O) / (1 - \gamma)$.

In words: if the data miss, with probability at least $1 - \delta$, a set of pairs that the policy
visits from some pair $y$ with discounted probability $D$, then for some reward the square root of
the variance, plus $2R/(1 - \gamma)$ times the contraction rate, plus the bias, is at least
$(1 - \delta) D R / (1 - \gamma)$, whatever the local update.

Source: [M. Rowland, W. Dabney and R. Munos, *Adaptive Trade-Offs in Off-Policy Learning*, AISTATS
2020 (read: Section 2 and its proofs in the appendix)][rowland2020adaptive], who bound the error by
the variance, the contraction rate and the bias, and prove the trade-off by the argument used here,
with the two rewards $\pm R \mathbf{1}_O$; they state it with the bias in the Euclidean norm.
Derived here: the formulation for every local update, without measurability of the set of observed
pairs, and the bias in the norm $\max_y |v(y)|$, which is at most the Euclidean norm. -/
theorem variance_add_contraction_add_bias_ge {Z : Ω → Set Y} {U : (Y → ℝ) → Ω → Y → ℝ}
    (hloc : ∀ r r' ω, (∀ y ∈ Z ω, r y = r' y) → U r ω = U r' ω)
    (hU : ∀ r y, MemLp (fun ω ↦ U r ω y) 2 μ) :
    (∀ {R δ : ℝ} {O : Finset Y}, 0 ≤ R → μ.real {ω | ∃ y ∈ O, y ∈ Z ω} ≤ δ → ∀ y,
      (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
          ∫ ω, ‖U (rewardOn O R) ω - mrpValue K hK hγ0 hγ1 (rewardOn O R)‖ ∂μ ∨
        (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
          ∫ ω, ‖U (rewardOn O (-R)) ω -
            mrpValue K hK hγ0 hγ1 (rewardOn O (-R))‖ ∂μ) ∧
    (∀ (r q Qt : Y → ℝ) (Γ : ℝ), ‖(fun y ↦ ∫ ω, U r ω y ∂μ) - Qt‖ ≤ Γ * ‖q - Qt‖ →
      ∫ ω, ‖U r ω - mrpValue K hK hγ0 hγ1 r‖ ∂μ ≤
        √(∑ y, variance (fun ω ↦ U r ω y) μ) + Γ * ‖q - Qt‖ + ‖Qt - mrpValue K hK hγ0 hγ1 r‖) ∧
    (∀ {R δ : ℝ} {O : Finset Y} (q Qp Qm : Y → ℝ) (Γp Γm : ℝ), 0 ≤ R →
      μ.real {ω | ∃ y ∈ O, y ∈ Z ω} ≤ δ → ‖q‖ ≤ R / (1 - γ) → ‖Qp‖ ≤ R / (1 - γ) →
      ‖Qm‖ ≤ R / (1 - γ) → 0 ≤ Γp → 0 ≤ Γm →
      ‖(fun y ↦ ∫ ω, U (rewardOn O R) ω y ∂μ) - Qp‖ ≤ Γp * ‖q - Qp‖ →
      ‖(fun y ↦ ∫ ω, U (rewardOn O (-R)) ω y ∂μ) - Qm‖ ≤ Γm * ‖q - Qm‖ → ∀ y,
      (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
          √(∑ y', variance (fun ω ↦ U (rewardOn O R) ω y') μ) + 2 * R / (1 - γ) * Γp +
            ‖Qp - mrpValue K hK hγ0 hγ1 (rewardOn O R)‖ ∨
        (1 - δ) * R * occupancyOn hK hγ0 hγ1 y O / (1 - γ) ≤
          √(∑ y', variance (fun ω ↦ U (rewardOn O (-R)) ω y') μ) +
            2 * R / (1 - γ) * Γm + ‖Qm - mrpValue K hK hγ0 hγ1 (rewardOn O (-R))‖) := by
  refine ⟨fun hR hδ y ↦ error_ge hK hγ0 hγ1 hloc hU hR hδ y,
    fun r q Qt Γ hΓ ↦ integral_norm_sub_le (hU r) _ q Qt hΓ, ?_⟩
  intro R δ O q Qp Qm Γp Γm hR hδ hq hQp hQm hΓp hΓm hp hm y
  have h1γ : 0 < 1 - γ := by linarith
  have hcon : ∀ Qt : Y → ℝ, ‖Qt‖ ≤ R / (1 - γ) → ∀ Γ : ℝ, 0 ≤ Γ →
      Γ * ‖q - Qt‖ ≤ 2 * R / (1 - γ) * Γ := fun Qt hQt Γ hΓ ↦ by
    have h2 : 2 * R / (1 - γ) = R / (1 - γ) + R / (1 - γ) := by ring
    have : ‖q - Qt‖ ≤ 2 * R / (1 - γ) := by
      rw [h2]
      exact (norm_sub_le q Qt).trans (add_le_add hq hQt)
    nlinarith
  rcases error_ge hK hγ0 hγ1 hloc hU hR hδ y with h | h
  · left
    have h2 := integral_norm_sub_le (hU (rewardOn O R))
      (mrpValue K hK hγ0 hγ1 (rewardOn O R)) q Qp hp
    linarith [hcon Qp hQp Γp hΓp]
  · right
    have h2 := integral_norm_sub_le (hU (rewardOn O (-R)))
      (mrpValue K hK hγ0 hγ1 (rewardOn O (-R))) q Qm hm
    linarith [hcon Qm hQm Γm hΓm]

end

end Cslib.Algorithms.Lean.MarkovDecision
