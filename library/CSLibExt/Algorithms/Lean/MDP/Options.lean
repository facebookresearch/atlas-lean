/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Order

/-!
# Planning with options

An option of a finite discounted Markov decision process `M` is a decision rule `π : S → A`
with termination probabilities `β : S → ℝ` in `[0, 1]`: started in a state, it plays `π`, and on
arriving in a state `y` it stops with probability `β y`. Its model is the pair `(R, F)` solving

  `R s = r s (π s) + γ * ∑ y, P s (π s) y * (1 - β y) * R y`,
  `F s x = γ * (P s (π s) x * β x + ∑ y, P s (π s) y * (1 - β y) * F y x)`;

for an option started in `s`, these are the equations of the expected discounted reward received
until it stops and of the discounted probability that it stops in `x`. For a nonempty finite family
of options, the Bellman operator of the family is `T V s = max_o (R o s + ∑ x, F o s x * V x)`.

* `optionBellman_fixedPoint`: the model equations have exactly one solution, with `F ≥ 0` and
  rows of `F` summing to at most `γ`; `T` is monotone and a `γ`-contraction, with exactly one fixed
  point `V_O`; `V_O ≤ V*`, with equality when every action is available as a one-step option
  (`β ≡ 1`) in every state.
* `bellman_iterate_le_optionBellman_iterate`: when every action is available as a one-step option,
  `T^n W ≥` the `n`-th value iterate of `W` for every `W`; `T^n W ≤ V*` when `W ≤ V*`, so that,
  started from the same `W ≤ V*`, value iteration with options is at every step at least as close to
  `V*`; and `V* - V_O ≤ max (V* - T V*) / (1 - γ)` for any family.

## Implementation notes

The family is indexed by a nonempty finite type, and the models are taken as hypotheses (they are
unique). The key fact is that `U = R + F W` solves `U = r_π + γ P_π (β W + (1 - β) U)`; with
`W = V*` and `T_π V* ≤ V*` this gives `R + F V* ≤ V*` by a maximum argument.

## References

* R. S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: A framework for temporal
  abstraction in reinforcement learning*, Artificial Intelligence 112(1–2), 181–211, 1999, Sections
  3.1 and 5, equations (10) and (13), pp. 190 and 192.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] {M : MDP S A ℝ} {γ : ℝ}

-- An operator on the functions of the states whose values at `V` and `W` differ in every state by at
-- most `γ` times the supremum distance of `V` and `W` is a contraction.
private theorem contractingWith_of_dist_le {T : (S → ℝ) → S → ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hT : ∀ V W s, |T V s - T W s| ≤ γ * dist V W) : ContractingWith γ.toNNReal T :=
  ⟨Real.toNNReal_lt_one.2 hγ1, LipschitzWith.of_dist_le_mul fun V W => by
    rw [Real.coe_toNNReal γ hγ0]
    exact (dist_pi_le_iff (mul_nonneg hγ0 dist_nonneg)).2 (hT V W)⟩

-- If `δ s ≤ c + ∑ x, w x * δ x` in every state `s`, for weights `w ≥ 0` (which may depend on `s`)
-- of total at most `γ < 1`, and `c ≥ 0`, then `δ ≤ c / (1 - γ)`.
private theorem le_div_of_le_add_sum {δ : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (hγ1 : γ < 1)
    (h : ∀ s, ∃ w : S → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x, w x ≤ γ ∧ δ s ≤ c + ∑ x, w x * δ x)
    (s : S) : δ s ≤ c / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  obtain ⟨s₀, -, hmax⟩ := Finset.exists_max_image Finset.univ δ ⟨s, Finset.mem_univ s⟩
  refine (hmax s (Finset.mem_univ s)).trans ?_
  obtain ⟨w, hw0, hw1, hδ⟩ := h s₀
  rcases le_or_gt (δ s₀) 0 with hn | hp
  · exact hn.trans (div_nonneg hc h1γ.le)
  · have hsum : ∑ x, w x * δ x ≤ γ * δ s₀ :=
      calc ∑ x, w x * δ x ≤ ∑ x, w x * δ s₀ := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hmax x (Finset.mem_univ x)) (hw0 x)
        _ = (∑ x, w x) * δ s₀ := by rw [Finset.sum_mul]
        _ ≤ γ * δ s₀ := mul_le_mul_of_nonneg_right hw1 hp.le
    rw [le_div_iff₀ h1γ]
    linarith

-- A combination with nonnegative weights of differences bounded by `d`.
private theorem abs_sum_mul_sub_le {w V W : S → ℝ} {d : ℝ} (hw0 : ∀ y, 0 ≤ w y)
    (h : ∀ y, |V y - W y| ≤ d) : |∑ y, w y * V y - ∑ y, w y * W y| ≤ (∑ y, w y) * d := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 y)]
  exact mul_le_mul_of_nonneg_left (h y) (hw0 y)

-- The weights `P s (π s) y * (1 - β y)` of continuing are nonnegative with total at most `1`.
private theorem continue_weights (hM : M.Stochastic) {π : S → A} {β : S → ℝ}
    (hβ : ∀ y, 0 ≤ β y ∧ β y ≤ 1) (s : S) :
    (∀ y, 0 ≤ M.prob s (π s) y * (1 - β y)) ∧ ∑ y, M.prob s (π s) y * (1 - β y) ≤ 1 := by
  refine ⟨fun y => mul_nonneg (hM.1 _ _ _) (sub_nonneg.2 (hβ y).2), ?_⟩
  calc ∑ y, M.prob s (π s) y * (1 - β y) ≤ ∑ y, M.prob s (π s) y := Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_right (hM.1 _ _ _) (by linarith [(hβ y).1])
    _ = 1 := hM.2 _ _

-- The same weights multiplied by `γ`.
private theorem continue_weights_mul (hM : M.Stochastic) (hγ0 : 0 ≤ γ) {π : S → A} {β : S → ℝ}
    (hβ : ∀ y, 0 ≤ β y ∧ β y ≤ 1) (s : S) :
    (∀ y, 0 ≤ γ * (M.prob s (π s) y * (1 - β y))) ∧
      ∑ y, γ * (M.prob s (π s) y * (1 - β y)) ≤ γ := by
  obtain ⟨h0, h1⟩ := continue_weights hM hβ s
  refine ⟨fun y => mul_nonneg hγ0 (h0 y), ?_⟩
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right hγ0 h1

-- The model `F` of an option is nonnegative, and each of its rows sums to at most `γ`.
private theorem optionModel_nonneg_sum_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : S → A} {β : S → ℝ} (hβ : ∀ y, 0 ≤ β y ∧ β y ≤ 1) {F : S → S → ℝ}
    (hF : ∀ s x, F s x =
      γ * (M.prob s (π s) x * β x + ∑ y, M.prob s (π s) y * (1 - β y) * F y x)) :
    (∀ s x, 0 ≤ F s x) ∧ ∀ s, ∑ x, F s x ≤ γ := by
  have hw := continue_weights_mul hM hγ0 hβ (π := π)
  constructor
  · intro s x
    have hδ : ∀ s, -F s x ≤ 0 + ∑ y, γ * (M.prob s (π s) y * (1 - β y)) * -F y x := fun s => by
      have h0 : 0 ≤ γ * (M.prob s (π s) x * β x) :=
        mul_nonneg hγ0 (mul_nonneg (hM.1 _ _ _) (hβ x).1)
      have e : γ * (M.prob s (π s) x * β x + ∑ y, M.prob s (π s) y * (1 - β y) * F y x) =
          γ * (M.prob s (π s) x * β x) + ∑ y, γ * (M.prob s (π s) y * (1 - β y)) * F y x := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [hF s x, e]
      simp only [mul_neg, Finset.sum_neg_distrib]
      linarith
    have := le_div_of_le_add_sum (δ := fun s => -F s x) le_rfl hγ1
      (fun s => ⟨_, (hw s).1, (hw s).2, hδ s⟩) s
    rw [zero_div] at this
    linarith
  · intro s
    set G : S → ℝ := fun s => ∑ x, F s x
    have hG : ∀ s, G s = γ * (∑ y, M.prob s (π s) y * β y +
        ∑ y, M.prob s (π s) y * (1 - β y) * G y) := fun s => by
      simp only [G]
      rw [Finset.sum_congr rfl fun x _ => hF s x, ← Finset.mul_sum, Finset.sum_add_distrib]
      congr 2
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    have hδ : ∀ s, G s - γ ≤ 0 + ∑ y, γ * (M.prob s (π s) y * (1 - β y)) * (G y - γ) := by
      intro s
      have h1 : ∑ y, M.prob s (π s) y * β y + ∑ y, M.prob s (π s) y * (1 - β y) * γ ≤ 1 := by
        rw [← Finset.sum_add_distrib]
        calc _ ≤ ∑ y, M.prob s (π s) y := Finset.sum_le_sum fun y _ => by
              have h := mul_nonneg (mul_nonneg (hM.1 s (π s) y) (sub_nonneg.2 (hβ y).2))
                (sub_nonneg.2 hγ1.le)
              nlinarith
          _ = 1 := hM.2 _ _
      have e : ∑ y, γ * (M.prob s (π s) y * (1 - β y)) * (G y - γ) =
          γ * ∑ y, M.prob s (π s) y * (1 - β y) * G y -
            γ * ∑ y, M.prob s (π s) y * (1 - β y) * γ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring
      rw [e, hG s]
      nlinarith [mul_le_mul_of_nonneg_left h1 hγ0]
    have := le_div_of_le_add_sum (δ := fun s => G s - γ) le_rfl hγ1
      (fun s => ⟨_, (hw s).1, (hw s).2, hδ s⟩) s
    rw [zero_div] at this
    simp only [G] at this
    linarith

-- Starting an option and receiving `V` where it stops is worth at most `V`, when `V` lies above
-- its update by the Bellman operator of the option's decision rule.
private theorem optionValue_le (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {π : S → A}
    {β : S → ℝ} (hβ : ∀ y, 0 ≤ β y ∧ β y ≤ 1) {R : S → ℝ} {F : S → S → ℝ}
    (hR : ∀ s, R s = M.reward s (π s) + γ * ∑ y, M.prob s (π s) y * (1 - β y) * R y)
    (hF : ∀ s x, F s x =
      γ * (M.prob s (π s) x * β x + ∑ y, M.prob s (π s) y * (1 - β y) * F y x))
    {V : S → ℝ} (hV : ∀ s, policyBellman M γ π V s ≤ V s) (s : S) :
    R s + ∑ x, F s x * V x ≤ V s := by
  set U : S → ℝ := fun s => R s + ∑ x, F s x * V x
  have hU : ∀ s, U s = M.reward s (π s) +
      γ * ∑ y, M.prob s (π s) y * (β y * V y + (1 - β y) * U y) := fun s => by
    have e2 : ∑ x, ∑ y, M.prob s (π s) y * (1 - β y) * F y x * V x =
        ∑ y, M.prob s (π s) y * (1 - β y) * ∑ x, F y x * V x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    have e : ∑ x, F s x * V x = γ * (∑ y, M.prob s (π s) y * β y * V y +
        ∑ y, M.prob s (π s) y * (1 - β y) * ∑ x, F y x * V x) := by
      calc ∑ x, F s x * V x = ∑ x, (γ * (M.prob s (π s) x * β x * V x) +
            γ * ∑ y, M.prob s (π s) y * (1 - β y) * F y x * V x) :=
            Finset.sum_congr rfl fun x _ => by rw [hF s x, ← Finset.sum_mul]; ring
        _ = γ * (∑ y, M.prob s (π s) y * β y * V y +
            ∑ x, ∑ y, M.prob s (π s) y * (1 - β y) * F y x * V x) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
        _ = _ := by rw [e2]
    have e3 : ∑ y, M.prob s (π s) y * (β y * V y + (1 - β y) * U y) =
        ∑ y, M.prob s (π s) y * (1 - β y) * R y + (∑ y, M.prob s (π s) y * β y * V y +
          ∑ y, M.prob s (π s) y * (1 - β y) * ∑ x, F y x * V x) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by simp only [U]; ring
    change R s + ∑ x, F s x * V x = _
    rw [e3, e, hR s]
    ring
  have hw := continue_weights_mul hM hγ0 hβ (π := π)
  have hδ : ∀ s, U s - V s ≤ 0 + ∑ y, γ * (M.prob s (π s) y * (1 - β y)) * (U y - V y) := by
    intro s
    have h1 := hV s
    simp only [policyBellman, qValue] at h1
    have e : ∑ y, γ * (M.prob s (π s) y * (1 - β y)) * (U y - V y) =
        γ * ∑ y, M.prob s (π s) y * (β y * V y + (1 - β y) * U y) -
          γ * ∑ y, M.prob s (π s) y * V y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, hU s]
    linarith
  have := le_div_of_le_add_sum (δ := fun s => U s - V s) le_rfl hγ1
    (fun s => ⟨_, (hw s).1, (hw s).2, hδ s⟩) s
  rw [zero_div] at this
  change R s + ∑ x, F s x * V x - V s ≤ 0 at this
  linarith

variable [Fintype A] [Nonempty A] {ι : Type*} [Fintype ι] [Nonempty ι]

-- The properties of the Bellman operator of a family of options used by both theorems.
private theorem optionBellman_props (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : ι → S → A} {β : ι → S → ℝ} (hβ : ∀ o y, 0 ≤ β o y ∧ β o y ≤ 1) {R : ι → S → ℝ}
    {F : ι → S → S → ℝ}
    (hR : ∀ o s, R o s =
      M.reward s (π o s) + γ * ∑ y, M.prob s (π o s) y * (1 - β o y) * R o y)
    (hF : ∀ o s x, F o s x =
      γ * (M.prob s (π o s) x * β o x + ∑ y, M.prob s (π o s) y * (1 - β o y) * F o y x)) :
    let T : (S → ℝ) → S → ℝ := fun V s =>
      Finset.univ.sup' Finset.univ_nonempty fun o => R o s + ∑ x, F o s x * V x
    (∀ o s x, 0 ≤ F o s x) ∧ (∀ o s, ∑ x, F o s x ≤ γ) ∧ Monotone T ∧
    (∀ V W : S → ℝ, ∀ d : ℝ, (∀ s, |V s - W s| ≤ d) → ∀ s, |T V s - T W s| ≤ γ * d) ∧
    (∀ (V W : S → ℝ) s, ∃ o, T V s - T W s ≤ ∑ x, F o s x * (V x - W x)) ∧
    (∀ s, T (optimalValue M γ hM hγ0 hγ1) s ≤ optimalValue M γ hM hγ0 hγ1 s) ∧
    ((∀ s a, ∃ o, (∀ y, β o y = 1) ∧ π o s = a) → ∀ V s, bellman M γ V s ≤ T V s) := by
  intro T
  have hb := fun o => optionModel_nonneg_sum_le hM hγ0 hγ1 (hβ o) (hF o)
  have hF0 : ∀ o s x, 0 ≤ F o s x := fun o => (hb o).1
  have hF1 : ∀ o s, ∑ x, F o s x ≤ γ := fun o => (hb o).2
  -- One option against another value.
  have hdiff : ∀ (V W : S → ℝ) s, ∃ o, T V s - T W s ≤ ∑ x, F o s x * (V x - W x) := by
    intro V W s
    obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun o => R o s + ∑ x, F o s x * V x)
    refine ⟨o, ?_⟩
    have hW : R o s + ∑ x, F o s x * W x ≤ T W s :=
      Finset.le_sup' (fun o => R o s + ∑ x, F o s x * W x) (Finset.mem_univ o)
    have e : ∑ x, F o s x * (V x - W x) = ∑ x, F o s x * V x - ∑ x, F o s x * W x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    change Finset.univ.sup' _ _ - T W s ≤ _
    rw [ho, e]
    linarith
  refine ⟨hF0, hF1, fun V W h s => Finset.sup'_mono_fun fun o _ => add_le_add le_rfl
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hF0 o s x)),
    fun V W d h s => ?_, hdiff, fun s => ?_, fun hcond V s => ?_⟩
  · have hd : 0 ≤ d := (abs_nonneg _).trans (h s)
    have hterm : ∀ o, |∑ x, F o s x * V x - ∑ x, F o s x * W x| ≤ γ * d := fun o =>
      (abs_sum_mul_sub_le (hF0 o s) h).trans (mul_le_mul_of_nonneg_right (hF1 o s) hd)
    have h1 : ∀ (V W : S → ℝ), (∀ o, |∑ x, F o s x * V x - ∑ x, F o s x * W x| ≤ γ * d) →
        T V s ≤ T W s + γ * d := fun V W hVW => Finset.sup'_le _ _ fun o _ => by
      have := Finset.le_sup' (fun o => R o s + ∑ x, F o s x * W x) (Finset.mem_univ o)
      linarith [(abs_le.1 (hVW o)).2]
    rw [abs_le]
    constructor
    · linarith [h1 W V fun o => by rw [abs_sub_comm]; exact hterm o]
    · linarith [h1 V W hterm]
  · refine Finset.sup'_le _ _ fun o _ => optionValue_le hM hγ0 hγ1 (hβ o) (hR o) (hF o)
      (fun s => (policyBellman_le_bellman _ _ s).trans
        (le_of_eq (congrFun (bellman_optimalValue hM hγ0 hγ1) s))) s
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (qValue M γ V s)
    obtain ⟨o, hβ1, hπ⟩ := hcond s a
    have hRo : R o s = M.reward s a := by
      rw [hR o s, hπ]
      simp [hβ1]
    have hFo : ∀ x, F o s x = γ * M.prob s a x := fun x => by
      rw [hF o s x, hπ]
      simp [hβ1]
    have hq : qValue M γ V s a = R o s + ∑ x, F o s x * V x := by
      simp only [qValue, hRo, hFo, Finset.mul_sum, mul_assoc]
    change Finset.univ.sup' _ _ ≤ _
    rw [ha, hq]
    exact Finset.le_sup' (fun o => R o s + ∑ x, F o s x * V x) (Finset.mem_univ o)

/-- **For a finite discounted Markov decision process with $0 \le \gamma < 1$, the model of every
option exists and is unique, and the Bellman operator of a nonempty finite family of options is a
monotone $\gamma$-contraction whose fixed point lies below the optimal value, with equality when
every action is available as an option of one step.** Let $M$ be a Markov decision process with a
finite set of states $S$, a nonempty finite set of actions $A$, real rewards $r(s, a)$ and
transition probabilities $P(s, a, y)$ that are nonnegative and sum to $1$ over $y$, and let $0 \le
\gamma < 1$. An option $o$ is a pair of a map $\pi_o : S \to A$ and a function $\beta_o : S \to [0,
1]$: started in a state, it plays $\pi_o$, and on arriving in a state $y$ it stops with probability
$\beta_o(y)$. Its model is a pair of functions $R_o : S \to \mathbb{R}$ and $F_o : S \times S \to
\mathbb{R}$ such that, for all states $s$ and $x$, $$R_o(s) = r(s, \pi_o(s)) + \gamma \sum_y P(s,
\pi_o(s), y) (1 - \beta_o(y)) R_o(y),$$ $$F_o(s, x) = \gamma \Big(P(s, \pi_o(s), x) \beta_o(x) +
\sum_y P(s, \pi_o(s), y) (1 - \beta_o(y)) F_o(y, x)\Big).$$ For a nonempty finite family $O$ of
options with models $(R_o, F_o)$, let $$(T_O V)(s) = \max_{o \in O} \Big(R_o(s) + \sum_x F_o(s, x)
V(x)\Big),$$ let $\|V - W\| = \max_s |V(s) - W(s)|$, taken to be zero if $S$ is empty, and let $V^*$
be the optimal value of $M$ with discount $\gamma$. Then:

1. for every option, each of the two equations has exactly one solution, and the solution
   satisfies $F_o(s, x) \ge 0$ and $\sum_x F_o(s, x) \le \gamma$ for all states $s$ and $x$;
2. $T_O$ is monotone and $\|T_O V - T_O W\| \le \gamma \|V - W\|$ for all $V$ and $W$; it has
   exactly one fixed point $V^*_O$, and $\|T_O^n V - V^*_O\| \le \gamma^n \|V - V^*_O\|$ for every
   $V$ and every $n$;
3. $V^*_O(s) \le V^*(s)$ for every state $s$, and $V^*_O = V^*$ if for every state $s$ and every
   action $a$ some option $o \in O$ satisfies $\pi_o(s) = a$ and $\beta_o(y) = 1$ for every $y$.

Source: R. S. Sutton, D. Precup and S. Singh, *Between MDPs and semi-MDPs: A framework for temporal
abstraction in reinforcement learning*, Artificial Intelligence 112(1–2), 181–211, 1999, gives the
two equations of the model of an option (Section 5), the Bellman equation of the optimal value with
options and value iteration with options (equations (10) and (13)), whose unique solution and
convergence it takes from the theory of semi-Markov decision processes; it states that options leave
the optimal value unchanged when every action is available as an option of one step (p. 190), which
is the equality of item 3, and notes that the value with options may otherwise be less than the
optimal value (p. 192). Derived here: items 1 and 2 as stated (existence, uniqueness, the bounds on
$F_o$, monotonicity, the contraction and the rate), the inequality $V^*_O \le V^*$ for every family,
and the proofs. -/
theorem optionBellman_fixedPoint (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : ι → S → A) (β : ι → S → ℝ) (hβ : ∀ o y, 0 ≤ β o y ∧ β o y ≤ 1) :
    (∀ o, ∃! R : S → ℝ, ∀ s,
      R s = M.reward s (π o s) + γ * ∑ y, M.prob s (π o s) y * (1 - β o y) * R y) ∧
    (∀ o, ∃! F : S → S → ℝ, ∀ s x,
      F s x = γ * (M.prob s (π o s) x * β o x + ∑ y, M.prob s (π o s) y * (1 - β o y) * F y x)) ∧
    ∀ (R : ι → S → ℝ) (F : ι → S → S → ℝ),
      (∀ o s, R o s =
        M.reward s (π o s) + γ * ∑ y, M.prob s (π o s) y * (1 - β o y) * R o y) →
      (∀ o s x, F o s x =
        γ * (M.prob s (π o s) x * β o x + ∑ y, M.prob s (π o s) y * (1 - β o y) * F o y x)) →
      let T : (S → ℝ) → S → ℝ := fun V s =>
        Finset.univ.sup' Finset.univ_nonempty fun o => R o s + ∑ x, F o s x * V x
      (∀ o s x, 0 ≤ F o s x) ∧ (∀ o s, ∑ x, F o s x ≤ γ) ∧ Monotone T ∧
      ContractingWith γ.toNNReal T ∧
      ∃ VO, T VO = VO ∧ (∀ V, T V = V → V = VO) ∧
        (∀ V (n : ℕ), dist (T^[n] V) VO ≤ γ ^ n * dist V VO) ∧
        (∀ s, VO s ≤ optimalValue M γ hM hγ0 hγ1 s) ∧
        ((∀ s a, ∃ o, (∀ y, β o y = 1) ∧ π o s = a) → VO = optimalValue M γ hM hγ0 hγ1) := by
  have hw := fun o => continue_weights hM (hβ o) (π := π o)
  -- A map `f ↦ c + γ * ∑ y, P s (π o s) y * (1 - β o y) * f y` contracts by `γ`.
  have hcont : ∀ o (c : S → ℝ), ContractingWith γ.toNNReal
      (fun f s => c s + γ * ∑ y, M.prob s (π o s) y * (1 - β o y) * f y) := fun o c =>
    contractingWith_of_dist_le hγ0 hγ1 fun V W s => by
      have e : c s + γ * ∑ y, M.prob s (π o s) y * (1 - β o y) * V y -
          (c s + γ * ∑ y, M.prob s (π o s) y * (1 - β o y) * W y) =
          γ * (∑ y, M.prob s (π o s) y * (1 - β o y) * V y -
            ∑ y, M.prob s (π o s) y * (1 - β o y) * W y) := by ring
      rw [e, abs_mul, abs_of_nonneg hγ0]
      refine mul_le_mul_of_nonneg_left ((abs_sum_mul_sub_le ((hw o s).1)
        (dist_le_pi_dist V W)).trans ?_) hγ0
      exact mul_le_of_le_one_left dist_nonneg (hw o s).2
  refine ⟨fun o => ?_, fun o => ?_, fun R F hR hF => ?_⟩
  · have hc := hcont o fun s => M.reward s (π o s)
    exact ⟨_, fun s => (congrFun hc.fixedPoint_isFixedPt s).symm,
      fun R hR => hc.fixedPoint_unique (funext fun s => (hR s).symm)⟩
  · have hc := fun x => hcont o fun s => γ * (M.prob s (π o s) x * β o x)
    refine ⟨fun s x => ContractingWith.fixedPoint _ (hc x) s, fun s x => ?_, fun G hG => ?_⟩
    · have h := congrFun (hc x).fixedPoint_isFixedPt s
      simp only at h ⊢
      rw [mul_add]
      exact h.symm
    · funext s x
      have h := (hc x).fixedPoint_unique (x := fun s => G s x) (funext fun s => by
        rw [hG s x, mul_add])
      exact congrFun h s
  intro T
  obtain ⟨hF0, hF1, hmono, hT, hdiff, hTV, hcond⟩ := optionBellman_props hM hγ0 hγ1 hβ hR hF
  have hdiff' : ∀ (V W : S → ℝ) s, ∃ o, T V s - T W s ≤ ∑ x, F o s x * (V x - W x) := hdiff
  have hTV' : ∀ s, T (optimalValue M γ hM hγ0 hγ1) s ≤ optimalValue M γ hM hγ0 hγ1 s := hTV
  have hcond' : (∀ s a, ∃ o, (∀ y, β o y = 1) ∧ π o s = a) →
      ∀ V s, bellman M γ V s ≤ T V s := hcond
  have hc : ContractingWith γ.toNNReal T :=
    contractingWith_of_dist_le hγ0 hγ1 fun V W => hT V W _ (dist_le_pi_dist V W)
  set VO := ContractingWith.fixedPoint T hc
  have hVO : T VO = VO := hc.fixedPoint_isFixedPt
  refine ⟨hF0, hF1, hmono, hc, VO, hVO, fun V hV => hc.fixedPoint_unique hV, fun V n => ?_,
    fun s => ?_, fun h => ?_⟩
  · have h := (hc.toLipschitzWith.iterate n).dist_le_mul V VO
    rwa [Function.iterate_fixed hVO, NNReal.coe_pow, Real.coe_toNNReal γ hγ0] at h
  · have h := le_div_of_le_add_sum (γ := γ)
      (δ := fun s => VO s - optimalValue M γ hM hγ0 hγ1 s) le_rfl hγ1 (fun s => by
        obtain ⟨o, ho⟩ := hdiff' VO (optimalValue M γ hM hγ0 hγ1) s
        refine ⟨F o s, hF0 o s, hF1 o s, ?_⟩
        have := hTV' s
        rw [hVO] at ho
        linarith) s
    rw [zero_div] at h
    linarith
  · have hfix : T (optimalValue M γ hM hγ0 hγ1) = optimalValue M γ hM hγ0 hγ1 :=
      funext fun s => le_antisymm (hTV' s) ((le_of_eq
        (congrFun (bellman_optimalValue hM hγ0 hγ1) s).symm).trans (hcond' h _ s))
    exact (hc.fixedPoint_unique hfix).symm

/-- **For a finite discounted Markov decision process with $0 \le \gamma < 1$ and a nonempty finite
family of options, value iteration with the options stays below the optimal value when started below
it, and is at every step at least ordinary value iteration when every action is available as an
option of one step.** Let $M$ be a Markov decision process with a finite set of states $S$, a
nonempty finite set of actions $A$, real rewards $r(s, a)$ and transition probabilities $P(s, a, y)$
that are nonnegative and sum to $1$ over $y$, and let $0 \le \gamma < 1$. Let $T$ be its Bellman
optimality operator, $(TV)(s) = \max_a \big(r(s, a) + \gamma \sum_y P(s, a, y) V(y)\big)$, and $V^*$
its optimal value with discount $\gamma$. Let $O$ be a nonempty finite family of options $o =
(\pi_o, \beta_o)$, with $\pi_o : S \to A$ and $\beta_o : S \to [0, 1]$, and let $R_o : S \to
\mathbb{R}$ and $F_o : S \times S \to \mathbb{R}$ satisfy, for all $o$, $s$ and $x$, $$R_o(s) = r(s,
\pi_o(s)) + \gamma \sum_y P(s, \pi_o(s), y) (1 - \beta_o(y)) R_o(y),$$ $$F_o(s, x) = \gamma
\Big(P(s, \pi_o(s), x) \beta_o(x) + \sum_y P(s, \pi_o(s), y) (1 - \beta_o(y)) F_o(y, x)\Big).$$ Let
$(T_O V)(s) = \max_{o \in O} \big(R_o(s) + \sum_x F_o(s, x) V(x)\big)$. Then:

1. if for every state $s$ and every action $a$ some option $o \in O$ satisfies $\pi_o(s) = a$
   and $\beta_o(y) = 1$ for every $y$, then $(T^n W)(s) \le (T_O^n W)(s)$ for every
   $W : S \to \mathbb{R}$, every $n$ and every state $s$;
2. if $W(s) \le V^*(s)$ for every state $s$, then $(T_O^n W)(s) \le V^*(s)$ for every $n$ and
   every state $s$;
3. if $T_O V_O = V_O$, then for every state $s$, $V^*(s) - V_O(s) \le \frac{1}{1 - \gamma} \max_{s'}
   \big(V^*(s') - (T_O V^*)(s')\big)$, where the maximum is read as $0$ when $S$ is empty.

Source: derived here; value iteration with options is described in R. S. Sutton, D. Precup and S.
Singh, *Between MDPs and semi-MDPs: A framework for temporal abstraction in reinforcement learning*,
Artificial Intelligence 112(1–2), 181–211, 1999, Section 3.1. -/
theorem bellman_iterate_le_optionBellman_iterate (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : ι → S → A) (β : ι → S → ℝ) (hβ : ∀ o y, 0 ≤ β o y ∧ β o y ≤ 1) (R : ι → S → ℝ)
    (F : ι → S → S → ℝ)
    (hR : ∀ o s, R o s =
      M.reward s (π o s) + γ * ∑ y, M.prob s (π o s) y * (1 - β o y) * R o y)
    (hF : ∀ o s x, F o s x =
      γ * (M.prob s (π o s) x * β o x + ∑ y, M.prob s (π o s) y * (1 - β o y) * F o y x)) :
    let T : (S → ℝ) → S → ℝ := fun V s =>
      Finset.univ.sup' Finset.univ_nonempty fun o => R o s + ∑ x, F o s x * V x
    ((∀ s a, ∃ o, (∀ y, β o y = 1) ∧ π o s = a) →
      ∀ W (n : ℕ) s, valueIteration M γ n W s ≤ T^[n] W s) ∧
    (∀ W, (∀ s, W s ≤ optimalValue M γ hM hγ0 hγ1 s) →
      ∀ (n : ℕ) s, T^[n] W s ≤ optimalValue M γ hM hγ0 hγ1 s) ∧
    ∀ VO, T VO = VO → ∀ s, optimalValue M γ hM hγ0 hγ1 s - VO s ≤
      (⨆ s', (optimalValue M γ hM hγ0 hγ1 s' - T (optimalValue M γ hM hγ0 hγ1) s')) /
        (1 - γ) := by
  intro T
  obtain ⟨hF0, hF1, hmono, -, hdiff, hTV, hcond⟩ := optionBellman_props hM hγ0 hγ1 hβ hR hF
  have hdiff' : ∀ (V W : S → ℝ) s, ∃ o, T V s - T W s ≤ ∑ x, F o s x * (V x - W x) := hdiff
  have hTV' : ∀ s, T (optimalValue M γ hM hγ0 hγ1) s ≤ optimalValue M γ hM hγ0 hγ1 s := hTV
  have hcond' : (∀ s a, ∃ o, (∀ y, β o y = 1) ∧ π o s = a) →
      ∀ V s, bellman M γ V s ≤ T V s := hcond
  have hmono' : Monotone T := hmono
  set Vs := optimalValue M γ hM hγ0 hγ1
  refine ⟨fun h W n => ?_, fun W hW n => ?_, fun VO hVO s => ?_⟩
  · induction n with
    | zero => exact fun s => le_rfl
    | succ n ih =>
        intro s
        rw [valueIteration, Function.iterate_succ_apply', ← valueIteration,
          Function.iterate_succ_apply']
        exact (bellman_mono hM hγ0 (fun s => ih s) s).trans (hcond' h _ s)
  · induction n with
    | zero => exact hW
    | succ n ih =>
        intro s
        rw [Function.iterate_succ_apply']
        exact (hmono' (fun s => ih s) s).trans (hTV' s)
  · set D := ⨆ s', (Vs s' - T Vs s')
    have hD : ∀ s', Vs s' - T Vs s' ≤ D :=
      le_ciSup (Finite.bddAbove_range fun s' => Vs s' - T Vs s')
    have hD0 : 0 ≤ D := (sub_nonneg.2 (hTV' s)).trans (hD s)
    exact le_div_of_le_add_sum (δ := fun s => Vs s - VO s) hD0 hγ1 (fun s => by
      obtain ⟨o, ho⟩ := hdiff' Vs VO s
      refine ⟨F o s, hF0 o s, hF1 o s, ?_⟩
      rw [hVO] at ho
      linarith [hD s]) s

end Cslib.Algorithms.Lean.MarkovDecision
