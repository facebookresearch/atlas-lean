/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.MemoryOneAdaptiveDynamics
public import Domains.Biology.Ecology.AlternatingDonationGame
import Mathlib.Tactic

/-!
# Reciprocity with errors: tit-for-tat echoes mistakes, win-stay, lose-shift corrects them

In the repeated prisoner's dilemma, tit-for-tat copies the co-player's last move. When every
move goes wrong with a small probability, how much does reciprocity still earn in the long run,
and does it matter which reciprocal strategy the co-player uses?

* `titForTat_withErrors_uniform`: against tit-for-tat with errors at a rate
  $0 < \varepsilon < 1$, every memory-one strategy $q$ with entries in $(0, 1)$,
  $q_{CC} + q_{CD} = 1$ and $q_{DC} + q_{DD} = 1$ gives the uniform stationary law
  $(1/4, 1/4, 1/4, 1/4)$, in either order of the players, and both earn $(R + S + T + P)/4$.
* `eq_one_of_isStationary_titForTat`: for $\varepsilon \ne 1/2$ these two equations are also
  necessary for the uniform law to be stationary.
* `winStayLoseShift_withErrors`: two players of win-stay, lose-shift with errors at the same rate
  $0 < \varepsilon < 1$ have one stationary law, with
  $v_{CD} = v_{DC} = \varepsilon (1 - \varepsilon)$, and its long-run payoff.
* `tendsto_longRunPayoff_winStayLoseShift`: that payoff tends to $R$ as $\varepsilon \to 0$.

**Reading.** Against itself, against tit-for-tat with errors at another rate and against win-stay,
lose-shift with errors, tit-for-tat with errors makes the outcomes $CC$, $CD$, $DC$ and $DD$ equally
likely in the stationary law, as if both players moved at random, so both earn $(R + S + T + P)/4$
however rare the errors. In the donation game with benefit $b$ and cost $c$,
$(R, S, T, P) = (b - c, -c, b, 0)$, this is $(b - c)/2$ (test). For two players of win-stay,
lose-shift with errors instead, the long-run payoff tends to $R$, the payoff of mutual cooperation,
as the errors become rare.

The statements on stationary laws and long-run payoffs assume $0 < \varepsilon < 1$; the converse
holds for every real $\varepsilon \ne 1/2$, $\varepsilon = 0$ included.

## References

* P. Molander, *The optimal level of generosity in a selfish, uncertain environment*, Journal of
  Conflict Resolution 29 (1985).
* M. Nowak and K. Sigmund, *A strategy of win-stay, lose-shift that outperforms tit-for-tat in the
  Prisoner's Dilemma game*, Nature 364 (1993), 56–58.
-/

@[expose] public section

namespace Domains.Biology.Ecology.ReciprocityWithErrors

open Filter Matrix Topology
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted (markovMatrix IsStationary payoffX)
open Domains.Biology.Ecology.MemoryOneQuadraticRatio (longRunPayoff)
open Domains.Biology.Ecology.MemoryNAdaptiveDynamics (IsInterior)
open Domains.Biology.Ecology.AlternatingDonationGame (withErrors)
open Domains.Biology.Ecology.MemoryOneAdaptiveDynamics (memoryOne_markovMatrix_stationary)
open Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet (markovMatrix_apply)
open Domains.Biology.Ecology.AlternatingDonationGame (withErrors_mem_Ioo)

/-! ### Stationary laws -/

-- The strategies with errors are interior when `0 < ε < 1`.
private lemma isInterior_withErrors {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {p : Fin 4 → ℝ}
    (hp : ∀ i, p i = 0 ∨ p i = 1) : IsInterior (withErrors ε p) := by
  intro i
  refine withErrors_mem_Ioo h0 h1 (fun j => ?_) i
  rcases hp j with h | h <;> rw [h] <;> norm_num

-- A stationary law is unique when both strategies are interior.
private lemma eq_of_isStationary {p q v w : Fin 4 → ℝ} (hp : IsInterior p) (hq : IsInterior q)
    (hv : IsStationary (markovMatrix p q) v) (hw : IsStationary (markovMatrix p q) w) :
    v = w :=
  ((memoryOne_markovMatrix_stationary 0 0 0 0 hp hq).1.unique hv hw)

-- The long-run payoff at a stationary law.
private lemma longRunPayoff_eq {p q v : Fin 4 → ℝ} (hp : IsInterior p) (hq : IsInterior q)
    (hv : IsStationary (markovMatrix p q) v) (R S T P : ℝ) :
    longRunPayoff R S T P p q = v 0 * R + v 1 * S + v 2 * T + v 3 * P := by
  rw [(memoryOne_markovMatrix_stationary R S T P hp hq).2 v hv]
  simp [dotProduct, Fin.sum_univ_four, payoffX]

-- The row vector of the uniform law times the outcome chain, tit-for-tat with errors first.
private lemma vecMul_uniform_left (ε : ℝ) (q : Fin 4 → ℝ) :
    (fun _ => (1 : ℝ) / 4) ᵥ* markovMatrix (withErrors ε ![1, 0, 1, 0]) q =
      ![((1 - ε) * (q 0 + q 1) + ε * (q 2 + q 3)) / 4,
        (2 - ((1 - ε) * (q 0 + q 1) + ε * (q 2 + q 3))) / 4,
        (ε * (q 0 + q 1) + (1 - ε) * (q 2 + q 3)) / 4,
        (2 - (ε * (q 0 + q 1) + (1 - ε) * (q 2 + q 3))) / 4] := by
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply, withErrors] <;> ring

-- The same, tit-for-tat with errors second.
private lemma vecMul_uniform_right (ε : ℝ) (q : Fin 4 → ℝ) :
    (fun _ => (1 : ℝ) / 4) ᵥ* markovMatrix q (withErrors ε ![1, 0, 1, 0]) =
      ![((1 - ε) * (q 0 + q 1) + ε * (q 2 + q 3)) / 4,
        (ε * (q 0 + q 1) + (1 - ε) * (q 2 + q 3)) / 4,
        (2 - ((1 - ε) * (q 0 + q 1) + ε * (q 2 + q 3))) / 4,
        (2 - (ε * (q 0 + q 1) + (1 - ε) * (q 2 + q 3))) / 4] := by
  funext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply, withErrors] <;> ring

-- The uniform law is a probability vector.
private lemma uniform_mem : (∀ i : Fin 4, 0 ≤ (fun _ => (1 : ℝ) / 4) i) ∧
    ∑ i : Fin 4, (fun _ => (1 : ℝ) / 4) i = 1 :=
  ⟨fun _ => by norm_num, by norm_num⟩

-- The uniform law is stationary against tit-for-tat with errors.
private lemma isStationary_uniform_left (ε : ℝ) {q : Fin 4 → ℝ} (hq0 : q 0 + q 1 = 1)
    (hq2 : q 2 + q 3 = 1) :
    IsStationary (markovMatrix (withErrors ε ![1, 0, 1, 0]) q) fun _ => 1 / 4 := by
  refine ⟨?_, uniform_mem⟩
  rw [vecMul_uniform_left, hq0, hq2]
  funext j
  fin_cases j <;> norm_num

private lemma isStationary_uniform_right (ε : ℝ) {q : Fin 4 → ℝ} (hq0 : q 0 + q 1 = 1)
    (hq2 : q 2 + q 3 = 1) :
    IsStationary (markovMatrix q (withErrors ε ![1, 0, 1, 0])) fun _ => 1 / 4 := by
  refine ⟨?_, uniform_mem⟩
  rw [vecMul_uniform_right, hq0, hq2]
  funext j
  fin_cases j <;> norm_num

/-! ### Documented results -/

/-- **Against tit-for-tat with errors at a rate $0 < \varepsilon < 1$, in either order of the
players, every memory-one strategy $q$ with entries in $(0, 1)$, $q_{CC} + q_{CD} = 1$ and
$q_{DC} + q_{DD} = 1$ gives the uniform stationary law, and both players earn $(R + S + T + P)/4$ in
the long run, however rare the errors.** Two players repeat the prisoner's dilemma: in every round
each cooperates ($C$) or defects ($D$), and the outcome is $CC$, $CD$, $DC$ or $DD$, the first
letter being the first player's move. A memory-one strategy $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD})$
gives the probability of cooperating after each outcome of the previous round, read with the
player's own move first. Against a strategy $q$, with both players moving independently, the
outcomes form a Markov chain $M(p, q)$; a stationary law is a probability vector $v$ on
$\{CC, CD, DC, DD\}$ with $v M(p, q) = v$. When all entries of $p$ and $q$ lie in $(0, 1)$ there is
exactly one, and the long-run payoff of the first player for real stage payoffs $R, S, T, P$ is
$v_{CC} R + v_{CD} S + v_{DC} T + v_{DD} P$. Tit-for-tat with errors at rate $\varepsilon$
cooperates with probability $1 - \varepsilon$ after the co-player cooperated and $\varepsilon$ after
it defected: $(1 - \varepsilon, \varepsilon, 1 - \varepsilon, \varepsilon)$. Let
$0 < \varepsilon < 1$, and let $q$ have entries in $(0, 1)$ with $q_{CC} + q_{CD} = 1$ and
$q_{DC} + q_{DD} = 1$. Then the only stationary law of tit-for-tat with errors against $q$, and of
$q$ against it, is $(1/4, 1/4, 1/4, 1/4)$, and for all real $R, S, T, P$ both long-run payoffs are
$(R + S + T + P)/4$.

Source: in substance, the case where $q$ is tit-for-tat with errors at the same rate is that of P.
Molander, *The optimal level of generosity in a selfish, uncertain environment*, Journal of Conflict
Resolution 29 (1985). Derived here: the class of $q$, the whole stationary law and the two orders.
-/
theorem titForTat_withErrors_uniform {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) {q : Fin 4 → ℝ}
    (hq : IsInterior q) (hq0 : q 0 + q 1 = 1) (hq2 : q 2 + q 3 = 1) :
    (∀ v, IsStationary (markovMatrix (withErrors ε ![1, 0, 1, 0]) q) v ↔ v = fun _ => 1 / 4) ∧
      (∀ v, IsStationary (markovMatrix q (withErrors ε ![1, 0, 1, 0])) v ↔ v = fun _ => 1 / 4) ∧
      ∀ R S T P : ℝ,
        longRunPayoff R S T P (withErrors ε ![1, 0, 1, 0]) q = (R + S + T + P) / 4 ∧
          longRunPayoff R S T P q (withErrors ε ![1, 0, 1, 0]) = (R + S + T + P) / 4 := by
  have ht := isInterior_withErrors h0 h1 (p := ![1, 0, 1, 0]) (fun i => by fin_cases i <;> simp)
  have hl := isStationary_uniform_left ε hq0 hq2
  have hr := isStationary_uniform_right ε hq0 hq2
  refine ⟨fun v => ⟨fun hv => eq_of_isStationary ht hq hv hl, fun e => e ▸ hl⟩,
    fun v => ⟨fun hv => eq_of_isStationary hq ht hv hr, fun e => e ▸ hr⟩,
    fun R S T P => ⟨?_, ?_⟩⟩
  · rw [longRunPayoff_eq ht hq hl]
    ring
  · rw [longRunPayoff_eq hq ht hr]
    ring

/-- **For every real $\varepsilon \ne 1/2$, if the uniform law is stationary for tit-for-tat with
errors at rate $\varepsilon$ against a real vector $q$, then $q_{CC} + q_{CD} = 1$ and
$q_{DC} + q_{DD} = 1$.** For real vectors $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD})$ and $q$, let
$M(p, q)$ be the matrix whose entry from an outcome $s$ to an outcome $s'$ is the product of the
probabilities, $p_s$ or $1 - p_s$, of the first move of $s'$ and, $q$ being read with its player's
own move first, of the second move of $s'$; for entries in $[0, 1]$ it is the transition matrix of
the outcomes of the repeated prisoner's dilemma. Tit-for-tat with errors at rate $\varepsilon$
cooperates with probability $1 - \varepsilon$ after the co-player cooperated and $\varepsilon$ after
it defected: $(1 - \varepsilon, \varepsilon, 1 - \varepsilon, \varepsilon)$. If $u M(p, q) = u$ for
$p$ tit-for-tat with errors at rate $\varepsilon \ne 1/2$ and $u = (1/4, 1/4, 1/4, 1/4)$, then
$q_{CC} + q_{CD} = 1$ and $q_{DC} + q_{DD} = 1$.

Source: derived here. -/
theorem eq_one_of_isStationary_titForTat {ε : ℝ} (hε : ε ≠ 1 / 2) {q : Fin 4 → ℝ}
    (h : IsStationary (markovMatrix (withErrors ε ![1, 0, 1, 0]) q) fun _ => 1 / 4) :
    q 0 + q 1 = 1 ∧ q 2 + q 3 = 1 := by
  have e := h.1
  rw [vecMul_uniform_left] at e
  have h0 : ((1 - ε) * (q 0 + q 1) + ε * (q 2 + q 3)) / 4 = 1 / 4 := congrFun e 0
  have h2 : (ε * (q 0 + q 1) + (1 - ε) * (q 2 + q 3)) / 4 = 1 / 4 := congrFun e 2
  have hε' : (1 - 2 * ε) ≠ 0 := by
    intro h'
    exact hε (by linarith)
  have hd : (1 - 2 * ε) * ((q 0 + q 1) - (q 2 + q 3)) = 0 := by linear_combination 4 * (h0 - h2)
  rcases mul_eq_zero.1 hd with h' | h'
  · exact absurd h' hε'
  · constructor <;> nlinarith

/-- **Two players of win-stay, lose-shift with errors at the same rate $0 < \varepsilon < 1$ have
one stationary law, in which $CD$ and $DC$ each have probability $\varepsilon (1 - \varepsilon)$,
and the long-run payoff $R v_{CC} + (S + T) \varepsilon (1 - \varepsilon) + P v_{DD}$.** Two players
repeat the prisoner's dilemma: in every round each cooperates ($C$) or defects ($D$), and the
outcome is $CC$, $CD$, $DC$ or $DD$, the first letter being the first player's move. A memory-one
strategy $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD})$ gives the probability of cooperating after each
outcome of the previous round, read with the player's own move first. Against a strategy $q$, with
both players moving independently, the outcomes form a Markov chain $M(p, q)$; a stationary law is a
probability vector $v$ on $\{CC, CD, DC, DD\}$ with $v M(p, q) = v$. When all entries of $p$ and $q$
lie in $(0, 1)$ there is exactly one, and the long-run payoff of the first player for real stage
payoffs $R, S, T, P$ is $v_{CC} R + v_{CD} S + v_{DC} T + v_{DD} P$. Win-stay, lose-shift with
errors at rate $\varepsilon$ cooperates with probability $1 - \varepsilon$ after $CC$ and $DD$ and
$\varepsilon$ after $CD$ and $DC$: $(1 - \varepsilon, \varepsilon, \varepsilon, 1 - \varepsilon)$.
Let $0 < \varepsilon < 1$ and write $u = 1 - \varepsilon$. Then the only stationary law of two such
players is given by
$$v_{CC} = u^2 (1 - 2 \varepsilon u) + 2 \varepsilon^3 u, \qquad v_{CD} = v_{DC} = \varepsilon u,$$
$$v_{DD} = \varepsilon^2 (1 - 2 \varepsilon u) + 2 \varepsilon u^3,$$
and for all real $R, S, T, P$ the long-run payoff of each player is
$R v_{CC} + (S + T) \varepsilon (1 - \varepsilon) + P v_{DD}$.

Source: in substance, that win-stay, lose-shift corrects errors where tit-for-tat does not is in M.
Nowak and K. Sigmund, *A strategy of win-stay, lose-shift that outperforms tit-for-tat in the
Prisoner's Dilemma game*, Nature 364 (1993), 56–58. Derived here: the stationary law. -/
theorem winStayLoseShift_withErrors {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (∀ v, IsStationary (markovMatrix (withErrors ε ![1, 0, 0, 1]) (withErrors ε ![1, 0, 0, 1])) v ↔
      v = ![(1 - ε) ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε ^ 3 * (1 - ε), ε * (1 - ε),
        ε * (1 - ε), ε ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε * (1 - ε) ^ 3]) ∧
      ∀ R S T P : ℝ,
        longRunPayoff R S T P (withErrors ε ![1, 0, 0, 1]) (withErrors ε ![1, 0, 0, 1]) =
          R * ((1 - ε) ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε ^ 3 * (1 - ε)) +
            (S + T) * (ε * (1 - ε)) +
            P * (ε ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε * (1 - ε) ^ 3) := by
  have hw := isInterior_withErrors h0 h1 (p := ![1, 0, 0, 1]) (fun i => by fin_cases i <;> simp)
  have hu : 0 < 1 - ε := by linarith
  have hk : 0 ≤ 1 - 2 * ε * (1 - ε) := by nlinarith [sq_nonneg (1 - 2 * ε)]
  have hs : IsStationary (markovMatrix (withErrors ε ![1, 0, 0, 1]) (withErrors ε ![1, 0, 0, 1]))
      ![(1 - ε) ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε ^ 3 * (1 - ε), ε * (1 - ε),
        ε * (1 - ε), ε ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε * (1 - ε) ^ 3] := by
    refine ⟨?_, fun i => ?_, ?_⟩
    · funext j
      fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, markovMatrix_apply, withErrors] <;>
        ring
    · have hε : 0 ≤ ε := h0.le
      fin_cases i
      · exact add_nonneg (mul_nonneg (sq_nonneg _) hk)
          (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hε 3)) hu.le)
      · exact mul_nonneg hε hu.le
      · exact mul_nonneg hε hu.le
      · exact add_nonneg (mul_nonneg (sq_nonneg _) hk)
          (mul_nonneg (by linarith) (pow_nonneg hu.le 3))
    · simp [Fin.sum_univ_four]
      ring
  refine ⟨fun v => ⟨fun hv => eq_of_isStationary hw hw hv hs, fun e => e ▸ hs⟩,
    fun R S T P => ?_⟩
  rw [longRunPayoff_eq hw hw hs]
  simp
  ring

/-- **For all real stage payoffs, the long-run payoff of two players of win-stay, lose-shift with
errors at the same rate $\varepsilon$ tends to $R$ as $\varepsilon \to 0$ from above.** Two players
repeat the prisoner's dilemma: in every round each cooperates ($C$) or defects ($D$), and the
outcome is $CC$, $CD$, $DC$ or $DD$, the first letter being the first player's move. A memory-one
strategy $p = (p_{CC}, p_{CD}, p_{DC}, p_{DD})$ gives the probability of cooperating after each
outcome of the previous round, read with the player's own move first. Against a strategy $q$, with
both players moving independently, the outcomes form a Markov chain $M(p, q)$; a stationary law is a
probability vector $v$ on $\{CC, CD, DC, DD\}$ with $v M(p, q) = v$. When all entries of $p$ and $q$
lie in $(0, 1)$ there is exactly one, and the long-run payoff of the first player for real stage
payoffs $R, S, T, P$ is $v_{CC} R + v_{CD} S + v_{DC} T + v_{DD} P$. Win-stay, lose-shift with
errors at rate $\varepsilon$ cooperates with probability $1 - \varepsilon$ after $CC$ and $DD$ and
$\varepsilon$ after $CD$ and $DC$: $(1 - \varepsilon, \varepsilon, \varepsilon, 1 - \varepsilon)$.
Then the long-run payoff of two such players tends to $R$ as $\varepsilon$ tends to $0$ through
$(0, 1)$.

Source: in substance, the advantage of win-stay, lose-shift under rare errors is in M. Nowak and K.
Sigmund, *A strategy of win-stay, lose-shift that outperforms tit-for-tat in the Prisoner's Dilemma
game*, Nature 364 (1993), 56–58. Derived here: the limit. -/
theorem tendsto_longRunPayoff_winStayLoseShift (R S T P : ℝ) :
    Tendsto (fun ε => longRunPayoff R S T P (withErrors ε ![1, 0, 0, 1])
      (withErrors ε ![1, 0, 0, 1])) (𝓝[>] 0) (𝓝 R) := by
  set f : ℝ → ℝ := fun ε => R * ((1 - ε) ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε ^ 3 * (1 - ε)) +
    (S + T) * (ε * (1 - ε)) + P * (ε ^ 2 * (1 - 2 * ε * (1 - ε)) + 2 * ε * (1 - ε) ^ 3)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 R) := by
    have hc : Continuous f := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [f] using this
  refine hf.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
  exact ((winStayLoseShift_withErrors hε.1 hε.2).2 R S T P).symm

end Domains.Biology.Ecology.ReciprocityWithErrors

end
