/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ZeroSumLP
public import MathlibExt.Analysis.Convex.StdSimplexHull

/-!
# The optimal strategy sets of a zero-sum matrix game are convex

In the zero-sum game of a real $m \times n$ matrix $A$, the maximin strategies of the row player
(`MathlibExt.GameTheory.ZeroSumOptimal.IsMaximinStrategy`) and the minimax strategies of the column
player (`MathlibExt.GameTheory.ZeroSumOptimal.IsMinimaxStrategy`) form convex sets: a mixture of two
optimal strategies is optimal.

With at least one row and one column, `MathlibExt.GameTheory.ZeroSumLP.isMaximinStrategy_iff`
characterizes the maximin strategies as those whose payoff against every pure column is at least the
value of the game, and `MathlibExt.GameTheory.ZeroSumLP.isMinimaxStrategy_iff` does the same for the
column player. Both conditions are linear in the strategy, so they pass to mixtures, and
`MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights` provides the mixed strategy whose
weights are the mixture. If $m = 0$ or $n = 0$, the player with no pure strategies has no mixed
strategies, and every mixed strategy of the other player is optimal: one side of its defining
equation is an infimum or supremum over the empty type of strategies, which is $0$ by convention,
and the other side is a supremum or infimum of such zeros, hence also $0$.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ZeroSumOptimalConvex

open Matrix Convexity
open MathlibExt.GameTheory.ZeroSumOptimal MathlibExt.GameTheory.ZeroSumLP

/-- **The optimal strategy sets of a finite zero-sum matrix game are convex.** Let $m$ and $n$ be
natural numbers and let $A$ be a real $m \times n$ matrix, read as the zero-sum game in which the
row player, playing the mixed strategy $p \in \Delta_m$ against the column player's
$q \in \Delta_n$, receives $p^{\mathsf T} A q$ and the column player pays it; $\Delta_k$ is the set
of probability vectors in $\mathbb{R}^k$. A maximin strategy of the row player is a
$p \in \Delta_m$ with
$$\inf_{q \in \Delta_n} p^{\mathsf T} A q = \sup_{p' \in \Delta_m}
\inf_{q \in \Delta_n} (p')^{\mathsf T} A q,$$
and a minimax strategy of the column player is a $q \in \Delta_n$ with
$$\sup_{p \in \Delta_m} p^{\mathsf T} A q = \inf_{q' \in \Delta_n}
\sup_{p \in \Delta_m} p^{\mathsf T} A q',$$
where a supremum or infimum over the empty set is read as $0$. Then the set of maximin strategies
of the row player is a convex subset of $\Delta_m$, and the set of minimax strategies of the column
player is a convex subset of $\Delta_n$. Explicitly, if $p, p' \in \Delta_m$ are maximin strategies
and $0 \le \lambda \le 1$, then $\lambda p + (1 - \lambda) p'$ is a maximin strategy, and if
$q, q' \in \Delta_n$ are minimax strategies and $0 \le \lambda \le 1$, then
$\lambda q + (1 - \lambda) q'$ is a minimax strategy.

The page takes $m, n \ge 1$; no assumption on $m$ and $n$ is needed. If $m = 0$ or $n = 0$, the
player with no pure strategies has no mixed strategies, and every mixed strategy of the other
player is optimal, since one side of its equation is a supremum or infimum over the empty set of
strategies, hence $0$, and the other side is a supremum or infimum of such zeros, hence also $0$.

Source: [M. Dresher, *Games of Strategy: Theory and Applications* (Chapter 3, §3,
p. 39)][dresher1961games] (not read; unverified). The proof applies
`MathlibExt.GameTheory.ZeroSumLP.isMaximinStrategy_iff` and
`MathlibExt.GameTheory.ZeroSumLP.isMinimaxStrategy_iff` together with
`MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights`. -/
theorem convex_maximin_and_minimax_strategies {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Convex ℝ {w : Fin m → ℝ | ∃ p : StdSimplex ℝ (Fin m), IsMaximinStrategy A p ∧ ⇑p.weights = w} ∧
      Convex ℝ
        {w : Fin n → ℝ | ∃ q : StdSimplex ℝ (Fin n), IsMinimaxStrategy A q ∧ ⇑q.weights = w} ∧
      (∀ (p p' r : StdSimplex ℝ (Fin m)) (t : ℝ), 0 ≤ t → t ≤ 1 → IsMaximinStrategy A p →
        IsMaximinStrategy A p' → ⇑r.weights = t • ⇑p.weights + (1 - t) • ⇑p'.weights →
          IsMaximinStrategy A r) ∧
      (∀ (q q' r : StdSimplex ℝ (Fin n)) (t : ℝ), 0 ≤ t → t ≤ 1 → IsMinimaxStrategy A q →
        IsMinimaxStrategy A q' → ⇑r.weights = t • ⇑q.weights + (1 - t) • ⇑q'.weights →
          IsMinimaxStrategy A r) := by
  -- The standard simplex over the empty index type is empty: the weights cannot sum to one.
  have hempty : IsEmpty (StdSimplex ℝ (Fin 0)) :=
    ⟨fun p => by simpa [Subsingleton.elim p.weights 0] using p.total⟩
  -- A value at least `v` at two points is at least `v` at their mixture.
  have hmix : ∀ v a b t : ℝ, 0 ≤ t → t ≤ 1 → v ≤ a → v ≤ b → v ≤ t * a + (1 - t) * b :=
    fun v a b t ht0 ht1 ha hb => by nlinarith
  have hmix' : ∀ v a b t : ℝ, 0 ≤ t → t ≤ 1 → a ≤ v → b ≤ v → t * a + (1 - t) * b ≤ v :=
    fun v a b t ht0 ht1 ha hb => by nlinarith
  have hmax : ∀ (p p' r : StdSimplex ℝ (Fin m)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      IsMaximinStrategy A p → IsMaximinStrategy A p' →
        ⇑r.weights = t • ⇑p.weights + (1 - t) • ⇑p'.weights → IsMaximinStrategy A r := by
    intro p p' r t ht0 ht1 hp hp' hr
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hempty.elim p
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [IsMaximinStrategy, Real.iInf_of_isEmpty, Real.iSup_const_zero]
    rw [isMaximinStrategy_iff hm hn] at hp hp' ⊢
    intro j
    rw [hr, add_vecMul, smul_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact hmix _ _ _ t ht0 ht1 (hp j) (hp' j)
  have hmin : ∀ (q q' r : StdSimplex ℝ (Fin n)) (t : ℝ), 0 ≤ t → t ≤ 1 →
      IsMinimaxStrategy A q → IsMinimaxStrategy A q' →
        ⇑r.weights = t • ⇑q.weights + (1 - t) • ⇑q'.weights → IsMinimaxStrategy A r := by
    intro q q' r t ht0 ht1 hq hq' hr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact hempty.elim q
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [IsMinimaxStrategy, Real.iSup_of_isEmpty, Real.iInf_const_zero]
    rw [isMinimaxStrategy_iff hm hn] at hq hq' ⊢
    intro i
    rw [hr, mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    exact hmix' _ _ _ t ht0 ht1 (hq i) (hq' i)
  refine ⟨?_, ?_, hmax, hmin⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ a b ha hb hab
    obtain ⟨r, hr⟩ :=
      MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights ⟨p, rfl⟩ ⟨p', rfl⟩ ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact ⟨r, hmax p p' r a ha (by linarith) hp hp' hr, hr⟩
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ a b ha hb hab
    obtain ⟨r, hr⟩ :=
      MathlibExt.Analysis.Convex.StdSimplexHull.convex_range_weights ⟨q, rfl⟩ ⟨q', rfl⟩ ha hb hab
    have hb' : b = 1 - a := by linarith
    subst hb'
    exact ⟨r, hmin q q' r a ha (by linarith) hq hq' hr, hr⟩

end MathlibExt.GameTheory.ZeroSumOptimalConvex
