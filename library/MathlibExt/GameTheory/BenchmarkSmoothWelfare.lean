/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
import Mathlib.Tactic

/-!
# Smooth welfare relative to a benchmark

The social objective may exceed the sum of player utilities. Smoothness is needed only for the
chosen comparison profile, not for every potential comparison. We use the library's equilibrium
and regret predicates on negative utilities, since those predicates minimize costs.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercises 8.11–8.13, pp. 168–169 (questions in the welfare-maximization setting). The bounds for pure and correlated play and the explicit finite-horizon and asymptotic regret conclusions are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.BenchmarkWelfare

open Finset Filter NoRegretDynamics CorrelatedEquilibrium
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}

/-- **Welfare smoothness relative to one comparison profile.**
For finitely many players with arbitrary action sets, let $u_i$ and $V$ be real utilities and a
real welfare objective on pure profiles. Fix a benchmark $b$ and real parameters $λ,μ$. For
every profile $s$, welfare covers the sum of its utilities, and the sum of the utilities from
switching each player alone to $b_i$ is at least $λ V(b)-μ V(s)$. The benchmark need not be a
maximizer, and no equality between total utility and welfare is required.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.11, p. 168, (8.1)–(8.2) for the welfare cover and comparison-profile deviation inequality. The bounds below for this fixed-benchmark formulation are proved here. -/
def SmoothAt (u : I → (∀ i, A i) → ℝ) (V : (∀ i, A i) → ℝ) (b : ∀ i, A i) (lam mu : ℝ) : Prop :=
  (∀ s, ∑ i, u i s ≤ V s) ∧ ∀ s, lam * V b - mu * V s ≤ ∑ i, u i (Function.update s i (b i))

variable {u : I → (∀ i, A i) → ℝ} {V : (∀ i, A i) → ℝ} {b : (∀ i, A i)} {lam mu : ℝ}

/-- **Welfare at a pure Nash equilibrium.**
In a finite-player real-utility game with any action sets, suppose welfare covers total utility
and the game is $(λ,μ)$-smooth relative to $b$, with $1+μ>0$. At every pure Nash equilibrium
welfare is at least $λV(b)/(1+μ)$. In particular $b$ may be a social optimum.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.11, p. 168 (question for an optimal benchmark and Nash play). The bound without a maximizer requirement and with explicit denominator condition is proved here. -/
theorem pure_welfare (hs : SmoothAt u V b lam mu) (hm : 0 < 1 + mu) {s : ∀ i, A i}
    (hn : PotentialGame.IsPureNash (fun i x => -u i x) s) : lam * V b / (1 + mu) ≤ V s := by
  have dev := sum_le_sum (s := univ) (fun i _ => neg_le_neg_iff.mp (hn i (b i)))
  have le := (hs.2 s).trans (dev.trans (hs.1 s))
  apply (div_le_iff₀ hm).mpr; linarith only [le]

private lemma weighted {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (play : Ω → (∀ i, A i))
    (hn : ∀ t, 0 ≤ w t) (hs : SmoothAt u V b lam mu) (R : I → ℝ)
    (reg : ∀ i, ∑ t, w t * (u i (Function.update (play t) i (b i)) - u i (play t)) ≤ R i) :
    (∑ t, w t) * (lam * V b) - ∑ i, R i ≤ (1 + mu) * ∑ t, w t * V (play t) := by
  let gap := fun t i => u i (Function.update (play t) i (b i)) - u i (play t)
  have localBound (t : Ω) : lam * V b ≤ (1 + mu) * V (play t) + ∑ i, gap t i := by
    simp only [gap, sum_sub_distrib]; linarith [hs.1 (play t), hs.2 (play t)]
  have add := sum_le_sum (s := univ) (fun t _ => mul_le_mul_of_nonneg_left (localBound t) (hn t))
  have budget := sum_le_sum (s := univ) (fun i _ => reg i)
  change (∑ i, ∑ t, w t * gap t i) ≤ _ at budget
  rw [sum_comm] at budget
  simp_rw [← mul_sum] at budget
  have collect : ∑ t, w t * ((1 + mu) * V (play t) + ∑ i, gap t i) =
      (1 + mu) * ∑ t, w t * V (play t) + ∑ t, w t * ∑ i, gap t i := by
    simp only [mul_add, sum_add_distrib, mul_sum]; congr 1; apply sum_congr rfl; intros; ring
  rw [← sum_mul, collect] at add; linarith only [add, budget]

section Distribution
variable [∀ i, Fintype (A i)]

/-- **Expected welfare under benchmark deviation constraints.**
In a finite game, suppose real welfare covers total utility and smoothness holds only at a
fixed benchmark $b$ with $1+μ>0$. Let $p$ be any probability distribution on profiles. If each
player $i$ gains at most $ε_i$ in expectation by always using $b_i$ instead of following play,
then $\mathbb E_p[V]\ge(λV(b)-\sum_i ε_i)/(1+μ)$. No independence or conditional deviation
constraints are assumed. The errors may differ by player.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.12, p. 169, (8.3), asks for the correlated-equilibrium bound at an optimum. The single-benchmark distributional bound with separate additive errors is proved here. -/
theorem expected_welfare (hs : SmoothAt u V b lam mu) (hm : 0 < 1 + mu)
    (p : (∀ i, A i) → ℝ) (hp : IsDistribution p) (ε : I → ℝ)
    (hdev : ∀ i, ∑ s, p s * (u i (Function.update s i (b i)) - u i s) ≤ ε i) :
    (lam * V b - ∑ i, ε i) / (1 + mu) ≤ ∑ s, p s * V s := by
  have h := weighted p id hp.1 hs ε hdev
  simp only [hp.2, one_mul, id_eq] at h
  exact (div_le_iff₀ hm).mpr (by linarith only [h])

/-- **Smooth welfare at coarse and ordinary correlated equilibria.**
For finite player and action sets, suppose welfare dominates total utility and $(λ,μ)$-smoothness
holds at benchmark $b$, with $1+μ>0$. Every coarse correlated distribution earns expected welfare
at least $λV(b)/(1+μ)$; the same holds for a correlated equilibrium with recommendation-dependent
deviation tests. Both equilibrium predicates apply to costs given by negated utilities.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.12, p. 169 (question about an optimal benchmark and correlated play), and §8.4.1, Theorem 8.4.7(2), p. 163 (cost-minimization analogue). The welfare comparison for both equilibrium predicates relative to one benchmark is proved here. -/
theorem equilibrium_welfare [∀ i, DecidableEq (A i)] (hs : SmoothAt u V b lam mu) (hm : 0 < 1 + mu)
    (p : (∀ i, A i) → ℝ) :
    (IsCoarseCorrelatedEq (fun i s => -u i s) p 0 → lam * V b / (1 + mu) ≤ ∑ s, p s * V s) ∧
    (IsCorrelatedEq (fun i s => -u i s) p 0 → lam * V b / (1 + mu) ≤ ∑ s, p s * V s) := by
  have coarse (h : IsCoarseCorrelatedEq (fun i s => -u i s) p 0) := by
    apply expected_welfare hs hm p h.1 (fun _ => 0)
    intro i; have hh := h.2 i (b i)
    simp only [mul_neg, sum_neg_distrib, add_zero] at hh
    simp only [mul_sub, sum_sub_distrib]; linarith only [hh]
  have get (h : IsCoarseCorrelatedEq (fun i s => -u i s) p 0) :
      lam * V b / (1 + mu) ≤ ∑ s, p s * V s := by simpa using coarse h
  exact ⟨get, fun h => get (h.isCoarseCorrelatedEq (by simp))⟩
end Distribution

/-- **Finite-horizon welfare with heterogeneous external regret.**
For finitely many players with arbitrary action sets, let real welfare cover total utility and
assume smoothness at one benchmark $b$, with $1+μ>0$. Play any $T>0$ rounds. If the cumulative
gain of player $i$ from using any one fixed action throughout is at most $R_i$, then mean welfare
is at least $(λV(b)-(\sum_i R_i)/T)/(1+μ)$. No equilibrium assumption is made about the rounds.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.13 and (8.4), p. 169 (asymptotic no-regret question). The finite-prefix inequality with individual cumulative error budgets and arbitrary benchmark is proved here. -/
theorem mean_welfare (hs : SmoothAt u V b lam mu) (hm : 0 < 1 + mu) {T : ℕ} (ht : 0 < T)
    (play : Fin T → ∀ i, A i) (R : I → ℝ)
    (hreg : ∀ i a, regret (fun j s => -u j s) play i a ≤ R i) :
    (lam * V b - (∑ i, R i) / T) / (1 + mu) ≤ (∑ t, V (play t)) / T := by
  have bound (i : I) :
      (∑ t, (1 : ℝ) * (u i (Function.update (play t) i (b i)) - u i (play t))) ≤ R i := by
    simpa only [one_mul, sum_sub_distrib, regret, sum_neg_distrib, neg_sub_neg] using hreg i (b i)
  have h := weighted (fun _ => 1) play (fun _ => zero_le_one) hs R bound
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul] at h
  have tp : 0 < (T : ℝ) := by exact_mod_cast ht
  apply (div_le_iff₀ hm).mpr
  rw [div_mul_eq_mul_div, sub_div' tp.ne', div_le_div_iff_of_pos_right tp]; linarith only [h]

/-- **Sublinear external regret makes the positive welfare shortfall vanish.**
Fix a finite player set with arbitrary actions, a benchmark $b$, and real parameters with
$1+μ>0$. Welfare covers the sum of utilities and the game is smooth at $b$. In an infinite
sequence of profiles suppose that every player's cumulative gain from any fixed action on each
positive prefix of length $T$ is bounded by $R_i(T)$, with $R_i(T)/T\to0$. The positive part
of $λ V(b)/(1+μ)$ minus the prefix-average welfare tends to zero. When $V(b)>0$, dividing by
$V(b)$ gives the relative guarantee, with no claim that the sequence itself converges.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.13, p. 169, asks for asymptotic welfare under sublinear regret using (8.1), (8.2) and (8.4). The one-sided limit for a fixed benchmark and the normalized positive-value version are proved here. -/
theorem vanishing_shortfall (hs : SmoothAt u V b lam mu) (hm : 0 < 1 + mu)
    (play : ℕ → ∀ i, A i) (R : I → ℕ → ℝ)
    (sublinear : ∀ i, Tendsto (fun T : ℕ => R i T / T) atTop (𝓝 0))
    (hreg : ∀ T : ℕ, 0 < T → ∀ i a,
      regret (fun j s => -u j s) (fun t : Fin T => play t) i a ≤ R i T) :
    let avg := fun T : ℕ => (∑ t : Fin T, V (play t)) / T
    Tendsto (fun T => max 0 (lam * V b / (1 + mu) - avg T)) atTop (𝓝 0) ∧
      (0 < V b → Tendsto (fun T => max 0 (lam / (1 + mu) - avg T / V b)) atTop (𝓝 0)) := by
  let avg := fun T : ℕ => (∑ t : Fin T, V (play t)) / T
  let err := fun T : ℕ => (∑ i, R i T / T) / (1 + mu)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (tendsto_finsetSum univ (fun i _ => sublinear i)).div_const (1 + mu)
  have main : Tendsto (fun T => max 0 (lam * V b / (1 + mu) - avg T)) atTop (𝓝 0) := by
    have hmax : Tendsto (fun T => max 0 (err T)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).max herr
    apply squeeze_zero' (.of_forall (fun _ => le_max_left ..)) _ hmax
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with T ht
    apply max_le_max_left
    have h := mean_welfare hs hm ht (fun t : Fin T => play t) (fun i => R i T) (hreg T ht)
    dsimp [avg, err]; rw [← sum_div]; rw [sub_div] at h; linarith only [h]
  refine ⟨main, fun pos => ?_⟩
  have scaled := main.div_const (V b)
  convert scaled using 1
  · funext T; dsimp; rw [← max_div_div_right pos.le, zero_div]; congr 1; dsimp [avg]; field_simp
  · simp

end MathlibExt.GameTheory.BenchmarkWelfare
