/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.LogitEquilibriumUniqueness
public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
public import MathlibExt.GameTheory.PerturbedBestResponse

/-!
# Tests for the uniqueness of logit equilibria

* `two_actions_equality`: the first bound of one softmax step is an equality for two actions.
* `coordination_at_threshold`: at $c = 2\beta$ the coordination game has $I(A)\,I(B) = 16\beta^2$
  and still one logit equilibrium.
* `zero_interaction`: payoffs $f(x) + g(y)$ have interaction $0$, and the logit response does not
  depend on the other player.
* `unit_payoffs`: payoffs in $[0, 1]$ and a temperature above $\tfrac12$ give one equilibrium.
* `two_by_three`: a game with two and three actions, $I(A) = I(B) = 2$, one equilibrium and the
  ratio $1/4$ for alternating rounds.
* `preference_game_case`: the regularized preference game of the preference $\tfrac12$ has one
  Nash equilibrium, and the zero-sum game with payoffs $\pm\tfrac12$ has one logit equilibrium.
* `logitResponse_eq_choice`: the logit response is the perturbed best response of the entropy
  perturbation.
* `matching_pennies_cycles`: for $c > 2\beta > 0$, simultaneous updates in matching pennies return
  to the start after $4$ steps from a start other than the equilibrium.
* `nonzero_root_iff`: $a = \tanh(ca/(2\beta))$ has a solution $a \ne 0$ exactly when $c > 2\beta$.
-/

@[expose] public section

namespace CSLibExtTest.GameTheory.LogitEquilibriumUniquenessTests

open Finset Real Cslib.GameTheory.LogitEquilibriumUniqueness
open MathlibExt.Probability.MarkovMixing (tvDist)
open Cslib.Bioinformatics.Motifs.PWM.GoodWord (spread)

-- Distance zero means equality.
private lemma eq_of_tvDist_eq_zero' {S : Type*} [Fintype S] {μ ν : S → ℝ}
    (h : tvDist μ ν = 0) : μ = ν := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two] at h
  have h0 : ∑ x, |μ x - ν x| = 0 := by linarith
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 x (mem_univ x)
  linarith [abs_eq_zero.1 this]

/-- **The first bound of one softmax step is an equality for two actions.** For $t \ge 0$,
$u = (t/2, -t/2)$ and $v = (-t/2, t/2)$, the spread of $u - v$ is $2t$ and the total variation
distance of the two softmax vectors is $\tanh(t/2) = \tanh(2t/4)$. -/
theorem two_actions_equality {t : ℝ} (ht : 0 ≤ t) :
    spread (![t / 2, -t / 2] - ![-t / 2, t / 2]) = 2 * t ∧
    tvDist (softmax ![t / 2, -t / 2]) (softmax ![-t / 2, t / 2]) =
      tanh (spread (![t / 2, -t / 2] - ![-t / 2, t / 2]) / 4) := by
  have hw : (![t / 2, -t / 2] - ![-t / 2, t / 2] : Fin 2 → ℝ) = ![t, -t] := by
    funext i; fin_cases i <;> simp <;> ring
  have hs : spread (![t, -t] : Fin 2 → ℝ) = 2 * t := by
    rw [spread, Fintype.oscillation]
    have h1 : univ.sup' univ_nonempty (![t, -t] : Fin 2 → ℝ) = t := by
      apply le_antisymm
      · refine sup'_le _ _ fun i _ => ?_
        fin_cases i
        · simp
        · simp; linarith
      · exact le_sup'_of_le _ (mem_univ 0) (by simp)
    have h2 : univ.inf' univ_nonempty (![t, -t] : Fin 2 → ℝ) = -t := by
      apply le_antisymm
      · exact inf'_le_of_le _ (mem_univ 1) (by simp)
      · refine le_inf' _ _ fun i _ => ?_
        fin_cases i
        · simp; linarith
        · simp
    rw [h1, h2]; ring
  refine ⟨by rw [hw, hs], ?_⟩
  rw [hw, hs, show 2 * t / 4 = t / 2 by ring,
    MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two, Fin.sum_univ_two]
  have hE : 0 < exp (t / 2) + exp (-(t / 2)) := by positivity
  have htanh : tanh (t / 2) = (exp (t / 2) - exp (-(t / 2))) / (exp (t / 2) + exp (-(t / 2))) := by
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
    field_simp
  have hnn : 0 ≤ tanh (t / 2) := by
    rw [htanh]
    exact div_nonneg (by linarith [exp_le_exp.2 (show -(t / 2) ≤ t / 2 by linarith)]) hE.le
  simp only [softmax, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show -t / 2 = -(t / 2) by ring, add_comm (exp (-(t / 2))) (exp (t / 2))]
  rw [show exp (t / 2) / (exp (t / 2) + exp (-(t / 2))) -
      exp (-(t / 2)) / (exp (t / 2) + exp (-(t / 2))) = tanh (t / 2) by rw [htanh]; ring,
    show exp (-(t / 2)) / (exp (t / 2) + exp (-(t / 2))) -
      exp (t / 2) / (exp (t / 2) + exp (-(t / 2))) = -tanh (t / 2) by rw [htanh]; ring,
    abs_neg, abs_of_nonneg hnn]
  ring

/-- **The coordination game at the threshold.** For $c = 2\beta$ with $\beta > 0$, the game that
pays both players $c$ for the same action has $I(A) I(B) = 16 \beta^2$, so the condition
$I(A) I(B) < 16 \beta^2$ fails, and still $(\tfrac12, \tfrac12)$ is its only logit equilibrium. -/
theorem coordination_at_threshold {β : ℝ} (hβ : 0 < β) :
    interaction (fun x y : Fin 2 => if x = y then 2 * β else 0) *
        interaction (fun x y : Fin 2 => if x = y then 2 * β else 0) = 16 * β * β ∧
    ∀ p q : Fin 2 → ℝ, IsLogitEquilibrium (fun x y => if x = y then 2 * β else 0)
      (fun x y => if x = y then 2 * β else 0) β β p q ↔
        p = (fun _ => 1 / 2) ∧ q = fun _ => 1 / 2 := by
  obtain ⟨h1, h2, -⟩ := coordination_game (c := 2 * β) (by positivity) hβ
  exact ⟨by rw [h1]; ring, (h2 le_rfl).2⟩

/-- **Payoffs that do not interact.** If $A(x, y) = f(x) + g(y)$, then $I(A) = 0$, and the logit
response of the first player at a temperature $\beta > 0$ is the same against every two mixed
actions of the other player with the same total mass. -/
theorem zero_interaction (f : Fin 2 → ℝ) (g : Fin 3 → ℝ) {β : ℝ} (hβ : 0 < β)
    (q q' : Fin 3 → ℝ) (hq : ∑ y, q y = ∑ y, q' y) :
    interaction (fun x y => f x + g y) = 0 ∧
      logitResponse (fun x y => f x + g y) β q = logitResponse (fun x y => f x + g y) β q' := by
  have hI : interaction (fun x y => f x + g y) = 0 := by
    refine le_antisymm (Real.iSup_le (fun i => ?_) le_rfl) (Real.iSup_nonneg fun _ => abs_nonneg _)
    rw [show f i.1.1 + g i.2.1 - (f i.1.2 + g i.2.1) - (f i.1.1 + g i.2.2) + (f i.1.2 + g i.2.2) = 0
      by ring, abs_zero]
  refine ⟨hI, eq_of_tvDist_eq_zero' (le_antisymm ?_ ?_)⟩
  · have h := ((softmax_step (fun x y => f x + g y) hβ).2 q q' hq).1
    rw [hI, zero_mul, zero_div, tanh_zero] at h
    exact h
  · rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
    positivity

-- Payoffs in `[0, 1]` have interaction at most `2`.
private lemma interaction_le_two {X Y : Type*} {A : X → Y → ℝ}
    (hA : ∀ x y, 0 ≤ A x y ∧ A x y ≤ 1) : interaction A ≤ 2 := by
  refine Real.iSup_le (fun i => abs_le.2 ⟨?_, ?_⟩) (by norm_num) <;>
    linarith [hA i.1.1 i.2.1, hA i.1.2 i.2.1, hA i.1.1 i.2.2, hA i.1.2 i.2.2]

/-- **Payoffs in $[0, 1]$ and temperatures above $\tfrac12$.** For finite nonempty action sets,
payoffs with values in $[0, 1]$ and one temperature $\beta > \tfrac12$ for both players, there is
exactly one logit equilibrium. -/
theorem unit_payoffs {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {A B : X → Y → ℝ} (hA : ∀ x y, 0 ≤ A x y ∧ A x y ≤ 1) (hB : ∀ x y, 0 ≤ B x y ∧ B x y ≤ 1)
    {β : ℝ} (hβ : 1 / 2 < β) :
    ∃ p q, IsLogitEquilibrium A B β β p q ∧
      ∀ p' q', IsLogitEquilibrium A B β β p' q' → p' = p ∧ q' = q := by
  have h1 := interaction_le_two hA
  have h2 := interaction_le_two hB
  have h0 : 0 ≤ interaction A := Real.iSup_nonneg fun _ => abs_nonneg _
  have h0' : 0 ≤ interaction B := Real.iSup_nonneg fun _ => abs_nonneg _
  have h : interaction A * interaction B < 16 * β * β := by nlinarith
  obtain ⟨p, q, hpq, huniq, -, -⟩ := one_equilibrium (by linarith) (by linarith) h
  exact ⟨p, q, hpq, huniq⟩

/-- **A game with two and three actions.** With the payoffs $A = (1, 0, 0; 0, 1, 0)$ and
$B = (0, 1, 0; 0, 0, 1)$ and the temperature $1$ for both players, $I(A) = I(B) = 2$, so there is
exactly one logit equilibrium, and after $k$ alternating rounds from any vector $q_0$ of total
mass $1$ the second player's mixed action is within $(1/4)^k \mathrm{TV}(q_0, q)$ of it. -/
theorem two_by_three :
    interaction (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Fin 3 → ℝ) = 2 ∧
    interaction (![![0, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℝ) = 2 ∧
    ∃ p q, IsLogitEquilibrium (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Fin 3 → ℝ)
        ![![0, 1, 0], ![0, 0, 1]] 1 1 p q ∧
      (∀ p' q', IsLogitEquilibrium (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Fin 3 → ℝ)
        ![![0, 1, 0], ![0, 0, 1]] 1 1 p' q' → p' = p ∧ q' = q) ∧
      ∀ q₀ : Fin 3 → ℝ, ∑ y, q₀ y = 1 → ∀ k : ℕ,
        tvDist ((fun r => logitResponse (fun y x => (![![0, 1, 0], ![0, 0, 1]] :
          Fin 2 → Fin 3 → ℝ) x y) 1 (logitResponse ![![1, 0, 0], ![0, 1, 0]] 1 r))^[k] q₀) q ≤
          (1 / 4) ^ k * tvDist q₀ q := by
  set A : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0]] with hA
  set B : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 0, 1]] with hB
  have hAu : ∀ x y, 0 ≤ A x y ∧ A x y ≤ 1 := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [hA]
  have hBu : ∀ x y, 0 ≤ B x y ∧ B x y ≤ 1 := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [hB]
  have hIA : interaction A = 2 := by
    refine le_antisymm (interaction_le_two hAu) ?_
    have hle : |A 0 0 - A 1 0 - A 0 1 + A 1 1| ≤ interaction A :=
      le_ciSup (f := fun i : (Fin 2 × Fin 2) × (Fin 3 × Fin 3) =>
        |A i.1.1 i.2.1 - A i.1.2 i.2.1 - A i.1.1 i.2.2 + A i.1.2 i.2.2|)
        (Finite.bddAbove_range _) ((0, 1), (0, 1))
    have hval : |A 0 0 - A 1 0 - A 0 1 + A 1 1| = 2 := by simp [hA]; norm_num
    linarith
  have hIB : interaction B = 2 := by
    refine le_antisymm (interaction_le_two hBu) ?_
    have hle : |B 0 1 - B 1 1 - B 0 2 + B 1 2| ≤ interaction B :=
      le_ciSup (f := fun i : (Fin 2 × Fin 2) × (Fin 3 × Fin 3) =>
        |B i.1.1 i.2.1 - B i.1.2 i.2.1 - B i.1.1 i.2.2 + B i.1.2 i.2.2|)
        (Finite.bddAbove_range _) ((0, 1), (1, 2))
    have hval : |B 0 1 - B 1 1 - B 0 2 + B 1 2| = 2 := by simp [hB]; norm_num
    linarith
  have h : interaction A * interaction B < 16 * 1 * 1 := by rw [hIA, hIB]; norm_num
  obtain ⟨p, q, hpq, huniq, hiter, -⟩ := one_equilibrium (B := B) one_pos one_pos h
  refine ⟨hIA, hIB, p, q, hpq, huniq, fun q₀ hq₀ k => ?_⟩
  have := (hiter q₀ hq₀ k).1
  rw [hIA, hIB] at this
  convert this using 2
  norm_num

/-- The uniform law on two answers. -/
noncomputable def uniformTwo : PMF (Fin 2) :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])

/-- **The symmetric zero-sum case and the regularized preference game.** For the preference
$P = \tfrac12$ on two answers, the reference policy uniform and $\tau = 1$, the regularized
preference game has exactly one Nash equilibrium, and the zero-sum game with payoffs
$A = P$ and $B = -P$ at the temperatures $1$ has exactly one logit equilibrium. -/
theorem preference_game_case :
    (∃ ρstar : PMF (Fin 2),
      (∀ ρ ρ' : PMF (Fin 2),
        (IsMaxOn (fun σ => Cslib.MachineLearning.PreferenceGame.regularizedPreference
            (fun _ _ => (1 / 2 : ℝ)) uniformTwo 1 σ ρ') Set.univ ρ ∧
          IsMinOn (fun σ => Cslib.MachineLearning.PreferenceGame.regularizedPreference
            (fun _ _ => (1 / 2 : ℝ)) uniformTwo 1 ρ σ) Set.univ ρ') ↔
          ρ = ρstar ∧ ρ' = ρstar)) ∧
    ∃! s : (Fin 2 → ℝ) × (Fin 2 → ℝ), IsLogitEquilibrium (fun _ _ => (1 / 2 : ℝ))
      (fun _ _ => -(1 / 2 : ℝ)) 1 1 s.1 s.2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨ρs, h, -⟩ := Cslib.MachineLearning.PreferenceGame.exists_nashEquilibrium
      (P := fun _ _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
      (μ := uniformTwo) (fun y => by simp [uniformTwo]) one_pos
    exact ⟨ρs, h⟩
  · refine zero_sum_game ?_ one_pos one_pos
    refine le_antisymm (Real.iSup_le (fun i => ?_) le_rfl) (Real.iSup_nonneg fun _ => abs_nonneg _)
    simp

/-- **The logit response is the perturbed best response of the entropy perturbation.** For a
temperature $\beta > 0$, the logit response to $q$ is the perturbed best response for the
perturbation $\beta \sum_x z_x \log z_x$ to the payoff vector $x \mapsto \sum_y A(x, y) q(y)$. -/
theorem logitResponse_eq_choice {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    (A : X → Y → ℝ) {β : ℝ} (hβ : 0 < β) (q : Y → ℝ) :
    logitResponse A β q = MathlibExt.GameTheory.PerturbedBestResponse.choice
      (MathlibExt.GameTheory.PerturbedBestResponse.entropyPerturbation β)
      (fun x => ∑ y, A x y * q y) := by
  rw [MathlibExt.GameTheory.PerturbedBestResponse.choice_entropy hβ]
  rfl

/-- **Matching pennies cycles above the threshold.** For $c > 2\beta > 0$, there is $a \ne 0$ with
$a = \tanh(ca/(2\beta))$, and simultaneous logit updates in matching pennies from
$((1 + a)/2, (1 - a)/2)$ for the first player and $(\tfrac12, \tfrac12)$ for the second repeat
every $4$ steps and stay at total variation distance $|a|/2 > 0$, summed over the two players,
from $(\tfrac12, \tfrac12)$, the only logit equilibrium. -/
theorem matching_pennies_cycles {c β : ℝ} (hβ : 0 < β) (hc : 2 * β < c) :
    ∃ a : ℝ, a ≠ 0 ∧ 0 < |a| / 2 ∧
      (fun s : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (logitResponse (fun x y => if x = y then c else 0) β s.2,
          logitResponse (fun y x => -(if x = y then c else 0)) β s.1))^[4]
        (![(1 + a) / 2, (1 - a) / 2], fun _ => 1 / 2) =
      (![(1 + a) / 2, (1 - a) / 2], fun _ => 1 / 2) := by
  obtain ⟨-, -, h3⟩ := coordination_game (c := c) (by linarith) hβ
  obtain ⟨a, ha0, -, hfix, -⟩ := h3 hc
  refine ⟨a, ha0.ne', by positivity, (matching_pennies hβ hfix).1⟩

/-- **Nonzero solutions of $a = \tanh(ca/(2\beta))$.** For $c > 0$ and $\beta > 0$, a real
$a \ne 0$ with $a = \tanh(ca/(2\beta))$ exists exactly when $c > 2\beta$. -/
theorem nonzero_root_iff {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    (∃ a : ℝ, a ≠ 0 ∧ a = tanh (c * a / (2 * β))) ↔ 2 * β < c := by
  obtain ⟨-, h2, h3⟩ := coordination_game hc hβ
  constructor
  · rintro ⟨a, ha, hfix⟩
    by_contra hle
    exact ha ((h2 (not_lt.1 hle)).1 a hfix)
  · intro hlt
    obtain ⟨a, ha0, -, hfix, -⟩ := h3 hlt
    exact ⟨a, ha0.ne', hfix⟩

end CSLibExtTest.GameTheory.LogitEquilibriumUniquenessTests
