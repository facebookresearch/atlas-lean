/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import CSLibExt.Algorithms.Lean.MDP.Diameter
public import CSLibExt.Algorithms.Lean.MDP.AverageReward
public import CSLibExt.Algorithms.Lean.MDP.AverageRewardExistence.HittingComparison

/-!
# Average-reward existence from vanishing discount

Source: T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Chapter 38,
Theorem 38.2(a,c) on printed p. 518 and Exercise 38.10 on printed p. 541.

For a finite communicating stochastic MDP with rewards in `[0, 1]`, the
true discounted optimal values `optimalValue M γ` have uniformly bounded
span, a joint vanishing-discount subsequence yields an average-reward
Bellman solution, and the undiscounted greedy selector attains the
optimal gain. The uniform bound and joint limits are derived conclusions.
-/

@[expose] public section

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

variable {S A : Type u} [Fintype S] [Fintype A] [DecidableEq S]
  [Nonempty S] [Nonempty A]

/-- **Uniform span of discounted optimal values.**
For a communicating stochastic MDP with rewards in `[0, 1]`, for every
`0 ≤ γ < 1` and all starts `s t`, `|Vγ s - Vγ t| ≤ D` where
`D = (diameter).toReal` and `Vγ = optimalValue M γ`. The bound is
independent of `γ` and valid for `s = t`, including a one-state MDP of
diameter zero. -/
theorem discounted_optimal_value_span_le_diameter
    (M : MDP S A ℝ) (hM : M.Stochastic)
    (hrew : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (hcomm : M.Communicating hM)
    (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s t : S) :
    |optimalValue M γ hM hγ0 hγ1 s - optimalValue M γ hM hγ0 hγ1 t| ≤
      (M.diameter hM).toReal := by
  classical
  -- Actual optimal value and its fixed-point equation.
  set V : S → ℝ := optimalValue M γ hM hγ0 hγ1 with hV
  have hfix : bellman M γ V = V :=
    bellman_optimalValue (M := M) (γ := γ) (hM := hM) (hγ0 := hγ0) (hγ1 := hγ1)
  have h1γ : (0 : ℝ) ≤ 1 - γ := by linarith
  have hγle1 : γ ≤ 1 := by linarith
  -- Row stochasticity facts used throughout.
  have hprob_nn : ∀ (x : S) (a : A) (y : S), 0 ≤ M.prob x a y := fun x a y =>
    hM.1 x a y
  have hprob_sum : ∀ (x : S) (a : A), ∑ y, M.prob x a y = 1 := fun x a =>
    hM.2 x a
  -- Step 1: uniform upper bound (1 - γ) * V y ≤ 1 for every y.
  have hUnif : ∀ y : S, (1 - γ) * V y ≤ 1 := by
    intro y
    -- Maximizer of V over univ.
    obtain ⟨z, _, hzmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset S) V Finset.univ_nonempty
    have hVz : V y ≤ V z := hzmax y (Finset.mem_univ y)
    -- Greedy action attains the Bellman maximum at z.
    have hgreedy : qValue M γ V z (greedy M γ V z) = bellman M γ V z :=
      qValue_greedy (M := M) (γ := γ) (V := V) (s := z)
    have hbellz : bellman M γ V z = V z := by rw [hfix]
    -- Unfold qValue shape: reward + γ * row average.
    have hq : qValue M γ V z (greedy M γ V z)
        = M.reward z (greedy M γ V z)
          + γ * ∑ w, M.prob z (greedy M γ V z) w * V w := by
      rfl
    have hrow_le : ∑ w, M.prob z (greedy M γ V z) w * V w ≤ V z := by
      have h1 : ∀ w : S, M.prob z (greedy M γ V z) w * V w
          ≤ M.prob z (greedy M γ V z) w * V z := by
        intro w
        apply mul_le_mul_of_nonneg_left (hzmax w (Finset.mem_univ w))
        exact hprob_nn _ _ _
      have h2 : ∑ w, M.prob z (greedy M γ V z) w * V z
          = V z := by
        rw [← Finset.sum_mul, hprob_sum, one_mul]
      exact le_trans (Finset.sum_le_sum (fun w _ => h1 w)) (le_of_eq h2)
    have hrw := (hrew z (greedy M γ V z)).2
    have hVzeq : V z = M.reward z (greedy M γ V z)
        + γ * ∑ w, M.prob z (greedy M γ V z) w * V w := by
      rw [← hbellz, ← hgreedy]; exact hq.symm
    have hVzz : V z ≤ 1 + γ * V z := by
      calc V z = M.reward z (greedy M γ V z)
            + γ * ∑ w, M.prob z (greedy M γ V z) w * V w := hVzeq
        _ ≤ 1 + γ * V z :=
          add_le_add hrw
            (mul_le_mul_of_nonneg_left hrow_le hγ0)
    -- From V z ≤ 1 + γ V z deduce (1 - γ) V z ≤ 1, then transfer to y.
    have h1z : (1 - γ) * V z ≤ 1 := by
      have hexpand : (1 - γ) * V z = V z - γ * V z := by
        rw [sub_mul, one_mul]
      rw [hexpand]
      linarith [hVzz]
    have hyz : (1 - γ) * V y ≤ (1 - γ) * V z :=
      mul_le_mul_of_nonneg_left hVz h1γ
    linarith
  -- Diameter finiteness from Communicating.
  have hDtop : M.diameter hM < ⊤ := hcomm
  have hDne : M.diameter hM ≠ ⊤ := ne_of_lt hDtop
  -- It suffices to bound each ordered difference V t - V s.
  suffices hdiff : ∀ a b : S, V b - V a ≤ (M.diameter hM).toReal by
    have h1 := hdiff s t
    have h2 := hdiff t s
    rw [abs_le]
    constructor <;> linarith
  intro a b
  by_cases hab : a = b
  · subst hab
    simp only [sub_self]
    exact ENNReal.toReal_nonneg
  · -- Potential W for the ordered pair (a := start, b := target).
    set W : S → ℝ := fun y => max (V b - V y) 0 with hWdef
    have hWnn : ∀ x, 0 ≤ W x := fun x => le_max_right _ _
    have hWt : W b = 0 := by simp [hWdef]
    -- Subsolution inequality against the stopped unit-reward operator.
    have hWsub : ∀ π : S → A, W ≤ policyBellman (M.stopAt b) 1 π W := by
      intro π x
      -- Policy Bellman is below Bellman; instantiate at the chosen action.
      have hpol : policyBellman M γ π V x ≤ bellman M γ V x :=
        policyBellman_le_bellman (M := M) (γ := γ) (π := π) (V := V) x
      have hbellx : bellman M γ V x = V x := by rw [hfix]
      -- Unfold to reward + γ * sum form.
      have hqpol : policyBellman M γ π V x
          = M.reward x (π x) + γ * ∑ y, M.prob x (π x) y * V y := by rfl
      have hrw0 := (hrew x (π x)).1
      have hγsum : γ * ∑ y, M.prob x (π x) y * V y ≤ V x := by
        have : M.reward x (π x) + γ * ∑ y, M.prob x (π x) y * V y ≤ V x := by
          rw [← hqpol]; exact le_trans hpol (le_of_eq hbellx)
        linarith
      -- Affine identity for the row average of differences.
      have haff : ∑ y, M.prob x (π x) y * (V b - V y)
          = V b - ∑ y, M.prob x (π x) y * V y := by
        simp only [mul_sub]
        rw [Finset.sum_sub_distrib]
        congr 1
        rw [← Finset.sum_mul, hprob_sum, one_mul]
      -- Replacing differences by W increases the row sum.
      have hmono : ∑ y, M.prob x (π x) y * (V b - V y)
          ≤ ∑ y, M.prob x (π x) y * W y := by
        apply Finset.sum_le_sum
        intro y _
        apply mul_le_mul_of_nonneg_left _ (hprob_nn x (π x) y)
        simp only [hWdef]
        exact le_max_left _ _
      have hWsum_nn : 0 ≤ ∑ y, M.prob x (π x) y * W y := by
        apply Finset.sum_nonneg
        intro y _
        exact mul_nonneg (hprob_nn x (π x) y) (hWnn y)
      have hkey : V b - V x ≤ 1 + ∑ y, M.prob x (π x) y * W y := by
        have hVb_sub : V b - V x
            ≤ V b - γ * ∑ y, M.prob x (π x) y * V y := by
          linarith [hγsum]
        have heq : V b - γ * ∑ y, M.prob x (π x) y * V y
            = (1 - γ) * V b
              + γ * (V b - ∑ y, M.prob x (π x) y * V y) := by ring
        have hdiff_eq : V b - ∑ y, M.prob x (π x) y * V y
            = ∑ y, M.prob x (π x) y * (V b - V y) := haff.symm
        have hdiff_le : V b - ∑ y, M.prob x (π x) y * V y
            ≤ ∑ y, M.prob x (π x) y * W y := by
          rw [hdiff_eq]
          exact hmono
        have hscaled : γ * (V b - ∑ y, M.prob x (π x) y * V y)
            ≤ γ * ∑ y, M.prob x (π x) y * W y :=
          mul_le_mul_of_nonneg_left hdiff_le hγ0
        have hUb := hUnif b
        have hcomb : (1 - γ) * V b
              + γ * (V b - ∑ y, M.prob x (π x) y * V y)
            ≤ 1 + γ * ∑ y, M.prob x (π x) y * W y :=
          add_le_add hUb hscaled
        have hγW : γ * ∑ y, M.prob x (π x) y * W y
            ≤ ∑ y, M.prob x (π x) y * W y := by
          have : γ * ∑ y, M.prob x (π x) y * W y
              ≤ 1 * ∑ y, M.prob x (π x) y * W y :=
            mul_le_mul_of_nonneg_right hγle1 hWsum_nn
          simpa using this
        linarith [hVb_sub, heq, hcomb, hγW]
      -- Identify the stopped row sum with the unstopped one using W b = 0.
      have hstop_row : ∑ y, (M.stopAt b).prob x (π x) y * W y
          = ∑ y, M.prob x (π x) y * W y := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : y = b
        · subst hy
          simp [hWt, MDP.stopAt]
        · simp only [MDP.stopAt, hy, ite_false]
      have hstop_rw : policyBellman (M.stopAt b) 1 π W x
          = 1 + ∑ y, M.prob x (π x) y * W y := by
        unfold policyBellman qValue
        rw [one_mul, hstop_row]
        rfl
      -- Both halves of the max are below the right-hand side.
      have hWx : W x ≤ 1 + ∑ y, M.prob x (π x) y * W y := by
        simp only [hWdef]
        apply max_le hkey
        linarith [hWsum_nn]
      rw [hstop_rw]
      exact hWx
    -- Apply the verified comparison helper for every stationary π.
    have hbound : ∀ π : S → A,
        ENNReal.ofReal (V b - V a) ≤ M.expectedHittingTime hM π a b := by
      intro π
      have hWsub' : W ≤ policyBellman (M.stopAt b) 1 π W := hWsub π
      have hhelp := MDP.ofReal_le_expectedHittingTime_of_subsolution
        (M := M) (hM := hM) (π := π) (t := b) (s := a) (W := W)
        (fun x => hWnn x) hWsub'
      -- ofReal (V b - V a) ≤ ofReal (W a).
      have hle : V b - V a ≤ W a := by simp [hWdef]
      have hmono := ENNReal.ofReal_le_ofReal hle
      -- W a = max .. so ofReal (W a) = ofReal (V b - V a) when positive,
      -- else both sides are trivial.
      exact le_trans hmono hhelp
    -- Collapse over π to the infimum, then embed into the diameter.
    have hinf : ENNReal.ofReal (V b - V a)
        ≤ ⨅ π : S → A, M.expectedHittingTime hM π a b :=
      le_iInf (fun π => hbound π)
    have hsup : (⨅ π : S → A, M.expectedHittingTime hM π a b)
        ≤ M.diameter hM := by
      unfold MDP.diameter
      apply le_iSup_of_le a
      apply le_iSup_of_le b
      apply le_iSup_of_le hab
      rfl
    have hD : ENNReal.ofReal (V b - V a) ≤ M.diameter hM :=
      le_trans hinf hsup
    -- Convert the ENNReal bound to a real bound.
    have hconv := (ENNReal.ofReal_le_iff_le_toReal hDne).mp hD
    exact hconv

/-- **Joint vanishing-discount limit.**
For a communicating stochastic MDP on finite nonempty state and action sets with rewards in
`[0, 1]`, fix an anchor `s₀`. There exist a strictly increasing discount sequence `gam` valued in
`Set.Ico (0 : ℝ) 1` and tending to `1` in its real coercions, a strictly increasing index map `phi`,
a scalar `ρ` and a table `v` with `v s₀ = 0`, such that on the same subsequence
`(1 - γ) • Vγ → const ρ` over all states and
`Vγ - const (Vγ s₀) → v`, and `IsACOE M ρ v`. Both limits share the one
common subsequence `phi` of the one discount sequence `gam`; each
`optimalValue` application is well-typed by the subtype property
projections of the actual discount. -/
theorem exists_average_reward_vanishing_discount
    (M : MDP S A ℝ) (hM : M.Stochastic)
    (hrew : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (hcomm : M.Communicating hM) (s₀ : S) :
    ∃ (gam : ℕ → Set.Ico (0 : ℝ) 1) (phi : ℕ → ℕ) (ρ : ℝ) (v : S → ℝ),
      StrictMono (fun n => ((gam n : ℝ))) ∧ StrictMono phi ∧
      Tendsto (fun n => ((gam n : ℝ))) atTop (𝓝 1) ∧
      v s₀ = 0 ∧ IsACOE M ρ v ∧
      Tendsto (fun k => (1 - ((gam (phi k) : ℝ))) •
        optimalValue M ((gam (phi k) : ℝ)) hM
          (gam (phi k)).property.1 (gam (phi k)).property.2)
        atTop (𝓝 (fun _ => ρ)) ∧
      Tendsto (fun k => optimalValue M ((gam (phi k) : ℝ)) hM
          (gam (phi k)).property.1 (gam (phi k)).property.2 -
        fun _ => optimalValue M ((gam (phi k) : ℝ)) hM
          (gam (phi k)).property.1 (gam (phi k)).property.2 s₀)
        atTop (𝓝 v) := by
  classical
  -- Real discounts γₙ = 1 - 1/(n+1).
  have hden_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hden_ne : ∀ n : ℕ, ((n : ℝ) + 1) ≠ 0 := fun n =>
    ne_of_gt (hden_pos n)
  have hgam0_nn : ∀ n : ℕ, 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (hden_pos n)]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h2 : 0 < 1 / ((n : ℝ) + 1) :=
      one_div_pos.mpr (hden_pos n)
    linarith
  have hgam0_lt : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < 1 := by
    intro n
    have h2 : 0 < 1 / ((n : ℝ) + 1) :=
      one_div_pos.mpr (hden_pos n)
    linarith
  let gam : ℕ → Set.Ico (0 : ℝ) 1 :=
    fun n => ⟨1 - 1 / ((n : ℝ) + 1), hgam0_nn n, hgam0_lt n⟩
  have hgam_val : ∀ n : ℕ, ((gam n : ℝ)) = 1 - 1 / ((n : ℝ) + 1) :=
    fun n => rfl
  -- Strict monotonicity by reciprocal reversal.
  have hgam_strict : StrictMono (fun n => ((gam n : ℝ))) := by
    intro a b hab
    simp only [hgam_val]
    have hden_lt : (a : ℝ) + 1 < (b : ℝ) + 1 := by
      have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      linarith
    have hrec : 1 / ((b : ℝ) + 1) < 1 / ((a : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (hden_pos a) hden_lt
    linarith
  -- Convergence to 1.
  have hrec_lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgam_lim : Tendsto (fun n => ((gam n : ℝ))) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hrec_lim
    simpa only [sub_zero] using h
  -- Actual optimal values, anchor, relative vectors, normalized gains.
  set D : ℝ := (M.diameter hM).toReal with hDdef
  have hDnn : 0 ≤ D := ENNReal.toReal_nonneg
  let Vn : ℕ → S → ℝ := fun n =>
    optimalValue M ((gam n : ℝ)) hM (gam n).property.1 (gam n).property.2
  let cn : ℕ → ℝ := fun n => Vn n s₀
  let Hn : ℕ → S → ℝ := fun n s => Vn n s - cn n
  let bn : ℕ → ℝ := fun n => (1 - ((gam n : ℝ))) * cn n
  have hH0 : ∀ n : ℕ, Hn n s₀ = 0 := fun n => sub_self _
  have hHbound : ∀ n : ℕ, ∀ s : S, |Hn n s| ≤ D := by
    intro n s
    simp only [Hn, cn, Vn]
    exact discounted_optimal_value_span_le_diameter M hM hrew hcomm
      ((gam n : ℝ)) (gam n).property.1 (gam n).property.2 s s₀
  -- One compact set for the relative vectors.
  have hcompact : IsCompact {u : S → ℝ | ∀ s, u s ∈ Set.Icc (-D) D} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hHmem : ∀ n : ℕ, Hn n ∈ {u : S → ℝ | ∀ s, u s ∈ Set.Icc (-D) D} := by
    intro n s
    have h := hHbound n s
    rw [abs_le] at h
    rw [Set.mem_Icc]
    constructor <;> linarith
  obtain ⟨v, _, φ, hφmono, hHlim⟩ :=
    IsCompact.tendsto_subseq hcompact hHmem
  have hφtop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have hγφ : Tendsto (fun k => ((gam (φ k) : ℝ))) atTop (𝓝 1) :=
    hgam_lim.comp hφtop
  -- Anchor coordinate determines v s₀.
  have hv0 : v s₀ = 0 := by
    have hcoord : Tendsto (fun k => (Hn (φ k)) s₀) atTop (𝓝 (v s₀)) :=
      (tendsto_pi_nhds.mp hHlim) s₀
    simp only [hH0] at hcoord
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds
    have huniq := tendsto_nhds_unique hcoord hzero
    simpa using huniq
  -- Exact centered Bellman identity at finite discount.
  have hq_shift : ∀ (n : ℕ) (s : S) (a : A),
      qValue M ((gam n : ℝ)) (Vn n) s a =
        qValue M ((gam n : ℝ)) (Hn n) s a + ((gam n : ℝ)) * cn n := by
    intro n s a
    have hVeq : ∀ y : S, Vn n y = Hn n y + cn n := fun y => by
      simp [Hn, cn]
    have hrow : ∑ y, M.prob s a y = 1 := hM.2 s a
    have hqV : qValue M ((gam n : ℝ)) (Vn n) s a =
        M.reward s a + ((gam n : ℝ)) * ∑ y, M.prob s a y * Vn n y := rfl
    have hqH : qValue M ((gam n : ℝ)) (Hn n) s a =
        M.reward s a + ((gam n : ℝ)) * ∑ y, M.prob s a y * Hn n y := rfl
    rw [hqV, hqH]
    have hsum : ∑ y, M.prob s a y * Vn n y =
        ∑ y, M.prob s a y * Hn n y + cn n := by
      have : ∑ y, M.prob s a y * Vn n y =
          ∑ y, (M.prob s a y * Hn n y + M.prob s a y * cn n) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [hVeq y, mul_add]
      rw [this, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_mul, hrow, one_mul]
    rw [hsum, mul_add]
    ring
  have hident : ∀ (n : ℕ) (s : S),
      bn n + Hn n s = bellman M ((gam n : ℝ)) (Hn n) s := by
    intro n s
    have hfix : bellman M ((gam n : ℝ)) (Vn n) = Vn n :=
      bellman_optimalValue (M := M) (γ := ((gam n : ℝ))) (hM := hM)
        (hγ0 := (gam n).property.1) (hγ1 := (gam n).property.2)
    have hbell_max : bellman M ((gam n : ℝ)) (Vn n) s =
        bellman M ((gam n : ℝ)) (Hn n) s + ((gam n : ℝ)) * cn n := by
      have hsupV : bellman M ((gam n : ℝ)) (Vn n) s =
          Finset.univ.sup' Finset.univ_nonempty
            (fun a => qValue M ((gam n : ℝ)) (Vn n) s a) := by
        rfl
      have hsupH : bellman M ((gam n : ℝ)) (Hn n) s =
          Finset.univ.sup' Finset.univ_nonempty
            (fun a => qValue M ((gam n : ℝ)) (Hn n) s a) := by
        rfl
      rw [hsupV, hsupH]
      have heq : ∀ a ∈ (Finset.univ : Finset A),
          qValue M ((gam n : ℝ)) (Vn n) s a =
            qValue M ((gam n : ℝ)) (Hn n) s a + ((gam n : ℝ)) * cn n :=
        fun a _ => hq_shift n s a
      have hcongr := Finset.sup'_congr Finset.univ_nonempty rfl heq
      rw [hcongr]
      exact (Finset.sup'_add Finset.univ
        (fun a => qValue M ((gam n : ℝ)) (Hn n) s a)
        (((gam n : ℝ)) * cn n) Finset.univ_nonempty).symm
    have hVs : Vn n s = Hn n s + cn n := by simp [Hn]
    have hfixs : bellman M ((gam n : ℝ)) (Vn n) s = Vn n s := by
      rw [hfix]
    simp only [bn]
    linarith [hbell_max, hVs, hfixs]
  -- Continuity of the Bellman map in (γ, V) at fixed s.
  have hq_cont : ∀ s : S, ∀ a : A,
      Continuous (fun z : ℝ × (S → ℝ) => qValue M z.1 z.2 s a) := by
    intro s a
    have heq : (fun z : ℝ × (S → ℝ) => qValue M z.1 z.2 s a) =
        (fun z : ℝ × (S → ℝ) =>
          M.reward s a + z.1 * ∑ y, M.prob s a y * z.2 y) := by
      funext z
      rfl
    rw [heq]
    apply Continuous.add continuous_const
    apply Continuous.mul continuous_fst
    apply continuous_finsetSum (Finset.univ : Finset S)
    intro y _
    exact Continuous.mul continuous_const
      ((continuous_apply y).comp continuous_snd)
  have hbell_cont : ∀ s : S,
      Continuous (fun z : ℝ × (S → ℝ) => bellman M z.1 z.2 s) := by
    intro s
    let G : A → (ℝ × (S → ℝ)) → ℝ :=
      fun a z => qValue M z.1 z.2 s a
    have hGcont : ∀ a ∈ (Finset.univ : Finset A), Continuous (G a) :=
      fun a _ => hq_cont s a
    have hsup : Continuous (Finset.univ.sup' Finset.univ_nonempty G) :=
      Continuous.finset_sup' Finset.univ_nonempty hGcont
    have heq : (fun z : ℝ × (S → ℝ) => bellman M z.1 z.2 s) =
        Finset.univ.sup' Finset.univ_nonempty G := by
      funext z
      have h := Finset.sup'_apply Finset.univ_nonempty G z
      have h2 : bellman M z.1 z.2 s =
          Finset.univ.sup' Finset.univ_nonempty (fun a => G a z) := by
        rfl
      exact h2.trans h.symm
    rw [heq]
    exact hsup
  -- Limits along the single subsequence.
  have hpair : Tendsto (fun k : ℕ => (((gam (φ k) : ℝ)), Hn (φ k)))
      atTop (𝓝 (1, v)) :=
    Filter.Tendsto.prodMk_nhds hγφ hHlim
  have hbell_lim : ∀ s : S, Tendsto
      (fun k : ℕ => bellman M ((gam (φ k) : ℝ)) (Hn (φ k)) s)
      atTop (𝓝 (bellman M 1 v s)) := by
    intro s
    let B : ℝ × (S → ℝ) → ℝ := fun z => bellman M z.1 z.2 s
    have hBcont : Continuous B := hbell_cont s
    have hBtend : Filter.Tendsto B (nhds (1, v))
        (nhds (bellman M 1 v s)) :=
      hBcont.tendsto (1, v)
    have hcomp := hBtend.comp hpair
    simpa only [Function.comp_def, B] using hcomp
  set ρ : ℝ := bellman M 1 v s₀ with hρdef
  have hb_lim : Tendsto (fun k : ℕ => bn (φ k)) atTop (𝓝 ρ) := by
    have h : Tendsto
        (fun k : ℕ => bellman M ((gam (φ k) : ℝ)) (Hn (φ k)) s₀)
        atTop (𝓝 ρ) := hbell_lim s₀
    have heq : (fun k : ℕ => bn (φ k)) =
        (fun k : ℕ => bellman M ((gam (φ k) : ℝ)) (Hn (φ k)) s₀) :=
      funext fun k => by
        have h := hident (φ k) s₀
        simp [hH0] at h
        linarith
    simpa only [heq] using h
  -- Uniqueness gives the average-reward equation at every s.
  have hacoe : IsACOE M ρ v := by
    unfold IsACOE
    intro s
    have hleft : Tendsto (fun k : ℕ => bn (φ k) + Hn (φ k) s)
        atTop (𝓝 (ρ + v s)) :=
      hb_lim.add ((tendsto_pi_nhds.mp hHlim) s)
    have hright : Tendsto (fun k : ℕ => bn (φ k) + Hn (φ k) s)
        atTop (𝓝 (bellman M 1 v s)) := by
      have h := hbell_lim s
      have heq : (fun k : ℕ => bn (φ k) + Hn (φ k) s) =
          (fun k : ℕ => bellman M ((gam (φ k) : ℝ)) (Hn (φ k)) s) :=
        funext fun k => hident (φ k) s
      simpa only [heq] using h
    exact tendsto_nhds_unique hleft hright
  -- Normalized gain limit at each s, then jointly.
  have hnorm_pt : ∀ s : S, Tendsto
      (fun k : ℕ => (1 - ((gam (φ k) : ℝ))) * Vn (φ k) s) atTop (𝓝 ρ) := by
    intro s
    have hdecomp : ∀ k : ℕ, (1 - ((gam (φ k) : ℝ))) * Vn (φ k) s =
        bn (φ k) + (1 - ((gam (φ k) : ℝ))) * Hn (φ k) s := by
      intro k
      simp only [bn, cn, Hn]
      ring
    have hone : Tendsto (fun k : ℕ => (1 - ((gam (φ k) : ℝ)))) atTop (𝓝 0) := by
      have h := hγφ
      have hsub : Tendsto (fun k : ℕ => 1 - ((gam (φ k) : ℝ))) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub h
      simpa using hsub
    have hHc : Tendsto (fun k : ℕ => Hn (φ k) s) atTop (𝓝 (v s)) :=
      (tendsto_pi_nhds.mp hHlim) s
    have hzero : Tendsto
        (fun k : ℕ => (1 - ((gam (φ k) : ℝ))) * Hn (φ k) s) atTop (𝓝 0) := by
      have h := hone.mul hHc
      simpa using h
    have hadd : Tendsto (fun k : ℕ => bn (φ k) +
        (1 - ((gam (φ k) : ℝ))) * Hn (φ k) s) atTop (𝓝 (ρ + 0)) :=
      hb_lim.add hzero
    simpa only [hdecomp, add_zero] using hadd
  have hnorm : Tendsto
      (fun k => (1 - ((gam (φ k) : ℝ))) • Vn (φ k)) atTop (𝓝 (fun _ => ρ)) := by
    rw [tendsto_pi_nhds]
    intro s
    have h := hnorm_pt s
    have heq : ∀ k : ℕ, ((1 - ((gam (φ k) : ℝ))) • Vn (φ k)) s =
        (1 - ((gam (φ k) : ℝ))) * Vn (φ k) s := fun k => smul_eq_mul _ _
    have hfun : Tendsto (fun k : ℕ => ((1 - ((gam (φ k) : ℝ))) • Vn (φ k)) s)
        atTop (𝓝 ((fun _ => ρ) s)) := by
      simpa only [heq] using h
    simpa using hfun
  have hrel : Tendsto (fun k => Vn (φ k) - fun _ => Vn (φ k) s₀) atTop (𝓝 v) := by
    have h : Tendsto (fun k : ℕ => Hn (φ k)) atTop (𝓝 v) := hHlim
    have heq : (fun k : ℕ => Hn (φ k)) =
        (fun k => Vn (φ k) - fun _ => Vn (φ k) s₀) := by
      funext k s
      simp [Hn, cn, Pi.sub_apply]
    rw [heq] at h
    exact h
  exact ⟨gam, φ, ρ, v, hgam_strict, hφmono, hgam_lim, hv0, hacoe, hnorm, hrel⟩

/-- **Existence of an average-reward Bellman solution.** For a communicating stochastic MDP on
finite nonempty state and action sets with rewards in `[0, 1]`, there actually exist `ρ` and `v`
with `IsACOE M ρ v`, via the actual discounted Bellman equation and row-stochasticity, subtracting
the anchor and passing a finite maximum and finite sums through the limit. -/
theorem exists_average_reward_acoe
    (M : MDP S A ℝ) (hM : M.Stochastic)
    (hrew : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (hcomm : M.Communicating hM) :
    ∃ ρ v, IsACOE M ρ v := by
  classical
  let s₀ : S := Classical.choice (inferInstance : Nonempty S)
  obtain ⟨gam, phi, ρ, v, _, _, _, _, hacoe, _, _⟩ :=
    exists_average_reward_vanishing_discount M hM hrew hcomm s₀
  exact ⟨ρ, v, hacoe⟩

/-- **Policy attainment from a Bellman solution.** For a communicating stochastic MDP on finite
nonempty state and action sets with rewards in `[0, 1]`, there exist `ρ` and bias `v` solving
`IsACOE M ρ v` such that, for the single deterministic stationary selector `greedy M 1 v`: every
admissible randomized history-dependent policy has upper gain at most
`ρ` from every start; ordinary expected finite-horizon means under that
selector converge to `ρ` from every start; `ρ` equals the existing
scalar `optimalGain M hM`; and that selector has upper gain equal to
`optimalGain M hM` from every start. -/
theorem exists_stationary_average_reward_optimal
    (M : MDP S A ℝ) (hM : M.Stochastic)
    (hrew : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ 1)
    (hcomm : M.Communicating hM) :
    ∃ (ρ : ℝ) (v : S → ℝ), IsACOE M ρ v ∧
    (∀ (π : HistoryPolicy (fun _ : S => (Set.univ : Set A))) (s₀ : S),
      upperGain M hM π s₀ ≤ ρ) ∧
    (∀ s₀ : S, Tendsto
      (fun N : ℕ => meanReward M hM (HistoryPolicy.ofStationary (greedy M 1 v)) s₀ N)
      atTop (𝓝 ρ)) ∧
    ρ = optimalGain M hM ∧
    (∀ s₀ : S, upperGain M hM (HistoryPolicy.ofStationary (greedy M 1 v)) s₀ =
      optimalGain M hM) := by
  classical
  obtain ⟨ρ, v, hsol⟩ := exists_average_reward_acoe M hM hrew hcomm
  exact ⟨ρ, v, hsol, average_reward_verification (M := M) hM hsol⟩

end Cslib.Algorithms.Lean.MarkovDecision
