/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram
public import MathlibExt.Probability.TotalVariationDistance
import CSLibExt.Crypto.Framework.TwoStageAdvantage

/-!
# Oracle programs are Lipschitz in their oracle's reply distributions

A probabilistic oracle program that asks at most `q` oracle queries on every path is run against
two stateful handlers from the same initial state. If, at every state and for every query, the
joint laws of reply and next state of the two handlers are within total variation distance `ε`,
for a real `ε ≥ 0`, then the laws of the returned values are within `q * ε`. Every type carries
its discrete measurable structure, so each total variation distance is a supremum over all
events.

The proof runs a hybrid argument by induction on the program, stated for Boolean tests of the
output and final state: for every such test, the distinguishing advantage between the two runs
is at most `q * ε`. At a query, `advantage_bind_le` replaces the first handler's reply law by the
second's at a cost of at most `ε` and compares the two continuations under the second law, where
the induction hypothesis bounds them; a private draw is shared by both runs and averages the
continuations' advantages. The probability of an event of the output is the winning probability
of the test that checks membership in it, which turns the bound on advantages into the bound on
total variation.

## Main results

* `totalVariationDist_map_fst_runProbabilisticOracle_le`: the output laws of the two runs are
  within total variation distance `q * ε`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (§3.4.1, the
  hybrid argument proving Theorem 3.2, pp. 57–59; §3.11, Theorems 3.10, 3.11 and 3.13,
  pp. 83–86)][boneh2023cryptography]
-/

public section

namespace Cslib.Crypto.Framework

universe u v w

open MathlibExt.Probability.TotalVariationDistance

/-- An average under a probability mass function of numbers in `[0, C]` is at most `C`. -/
private theorem tsum_toReal_mul_le {S : Type*} (μ : PMF S) {f : S → ℝ} {C : ℝ}
    (h₀ : ∀ s, 0 ≤ f s) (h₁ : ∀ s, f s ≤ C) : ∑' s, (μ s).toReal * f s ≤ C := by
  have hμ : Summable fun s => (μ s).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hone : ∑' s, (μ s).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq fun s => μ.apply_ne_top s, μ.tsum_coe, ENNReal.toReal_one]
  have hle : ∀ s, (μ s).toReal * f s ≤ (μ s).toReal * C := fun s =>
    mul_le_mul_of_nonneg_left (h₁ s) ENNReal.toReal_nonneg
  have hsum : Summable fun s => (μ s).toReal * f s :=
    Summable.of_nonneg_of_le (fun s => mul_nonneg ENNReal.toReal_nonneg (h₀ s)) hle
      (hμ.mul_right C)
  calc ∑' s, (μ s).toReal * f s ≤ ∑' s, (μ s).toReal * C := hsum.tsum_le_tsum hle (hμ.mul_right C)
    _ = C := by rw [tsum_mul_right, hone, one_mul]

/-- The hybrid argument: for every Boolean test `D` of the output and final state, and every
initial state, the two runs of a program asking at most `q` queries on every path have advantage
at most `q * ε`. -/
private theorem advantage_map_runProbabilisticOracle_le
    {Smp : SampleFam.{u}} {P : PFunctor.{u, u}} {σ : Type v} {X : Type w}
    (O O' : σ → (a : P.A) → PMF (P.B a × σ)) {ε : ℝ} (hε : 0 ≤ ε)
    (hO : ∀ (a : P.A) (s : σ), letI : MeasurableSpace (P.B a × σ) := ⊤
      totalVariationDist (O s a).toMeasure (O' s a).toMeasure ≤ ε)
    (D : X × σ → Bool) :
    ∀ (A : (WithSample Smp P).FreeM X) (q : ℕ), OracleBounded q A → ∀ s : σ,
      advantage ((runProbabilisticOracle O A s).map D)
        ((runProbabilisticOracle O' A s).map D) ≤ q * ε
  | .pure x, q, _, s => by
    change advantage ((PMF.pure (x, s)).map D) ((PMF.pure (x, s)).map D) ≤ q * ε
    rw [advantage_self]
    exact mul_nonneg q.cast_nonneg hε
  | .liftBind (.inl i) k, q, hA, s => by
    have hk : ∀ b, OracleBounded q (k b) :=
      (FreeM.costBoundedWith_liftBind_of_free rfl q).mp hA
    change advantage (((Smp.dist i).bind fun b => runProbabilisticOracle O (k b) s).map D)
      (((Smp.dist i).bind fun b => runProbabilisticOracle O' (k b) s).map D) ≤ q * ε
    rw [PMF.map_bind, PMF.map_bind]
    refine (advantage_bind_le _ _ _).1.trans ?_
    exact tsum_toReal_mul_le _ (fun _ => advantage_nonneg _ _)
      fun b => advantage_map_runProbabilisticOracle_le O O' hε hO D (k b) q (hk b) s
  | .liftBind (.inr a) k, 0, hA, _ => absurd hA (FreeM.not_costBoundedWith_zero_of_costly rfl)
  | .liftBind (.inr a) k, q + 1, hA, s => by
    have hk : ∀ b, OracleBounded q (k b) :=
      (FreeM.costBoundedWith_liftBind_of_costly rfl q).mp hA
    change advantage (((O s a).bind fun p => runProbabilisticOracle O (k p.1) p.2).map D)
      (((O' s a).bind fun p => runProbabilisticOracle O' (k p.1) p.2).map D) ≤ ↑(q + 1) * ε
    rw [PMF.map_bind, PMF.map_bind]
    let _ : MeasurableSpace (P.B a × σ) := ⊤
    refine ((advantage_bind_le (O' s a) _ _).2 (O s a)).trans ?_
    have hrest : ∑' p, ((O' s a) p).toReal *
        advantage ((runProbabilisticOracle O (k p.1) p.2).map D)
          ((runProbabilisticOracle O' (k p.1) p.2).map D) ≤ q * ε :=
      tsum_toReal_mul_le _ (fun _ => advantage_nonneg _ _)
        fun p => advantage_map_runProbabilisticOracle_le O O' hε hO D (k p.1) q (hk p.1) p.2
    calc _ ≤ ε + q * ε := add_le_add (hO a s) hrest
      _ = ↑(q + 1) * ε := by push_cast; ring

open scoped Classical in
/-- With every subset of the output type measurable, the probability of an event of the output
is the winning probability of the test that checks whether the output lies in it. -/
private theorem toReal_toMeasure_map_fst_apply {σ : Type v} {X : Type w} (r : PMF (X × σ))
    (E : Set X) :
    letI : MeasurableSpace X := ⊤
    ((r.map Prod.fst).toMeasure E).toReal = winProb (r.map fun p => decide (p.1 ∈ E)) := by
  let _ : MeasurableSpace X := ⊤
  have hpre : (fun p : X × σ => decide (p.1 ∈ E)) ⁻¹' {true} = Prod.fst ⁻¹' E := by
    ext p
    simp
  rw [winProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply, hpre,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (MeasurableSpace.measurableSet_top),
    PMF.toOuterMeasure_map_apply]

/-- **Oracle programs are Lipschitz in their oracle's reply distributions.**

Let $P$ be an oracle interface: a type of queries and, for each query $a$, a type $B(a)$ of
replies to $a$. Let $S$ be a family of private sampling operations, each with a type of outcomes
and a probability mass function on it; the types of queries, replies, sampling operations and
outcomes lie in one common universe. Let $\Sigma$ be a type of oracle states and $X$ a type of
outputs. Let $A$ be a probabilistic oracle program that asks queries of $P$, makes private draws
from $S$ and returns an element of $X$, and let $q$ be a natural number such that $A$ asks at most
$q$ queries along every path of its execution tree, private draws not being counted. Let $O$ and
$O'$ be stateful oracles: for every state $s \in \Sigma$ and query $a$, each gives a probability
mass function, $O(s, a)$ or $O'(s, a)$, on pairs of a reply in $B(a)$ and a next state in
$\Sigma$. Let $s_0 \in \Sigma$ be a state.

For probability mass functions $\mu$ and $\nu$ on one type, write $\Delta(\mu, \nu)$ for the
total variation distance $\sup_E |\mu(E) - \nu(E)|$ between their probability measures, the
supremum running over all subsets $E$ of that type. Let $\varepsilon \ge 0$ be a real number such
that $\Delta(O(s, a), O'(s, a)) \le \varepsilon$ for every query $a$ and every state $s$.

Run $A$ against $O$ from the state $s_0$: a query $a$ asked in a state $s$ gets a reply and a next
state drawn jointly from $O(s, a)$, and a private draw is sampled from its own distribution and
leaves the state unchanged. Let $A^{O}$ be the law of the value returned by $A$, the final state
being forgotten, and let $A^{O'}$ be defined in the same way with $O'$ in place of $O$, from the
same state $s_0$. Then

$$\Delta\bigl(A^{O}, A^{O'}\bigr) \le q\,\varepsilon.$$

Source: derived here, after [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
version 0.6 (§3.4.1, the hybrid argument proving Theorem 3.2, pp. 57–59; §3.11, Theorems 3.10,
3.11 and 3.13, pp. 83–86)][boneh2023cryptography]. -/
theorem totalVariationDist_map_fst_runProbabilisticOracle_le
    {Smp : SampleFam.{u}} {P : PFunctor.{u, u}} {σ : Type v} {X : Type w}
    (A : (WithSample Smp P).FreeM X) (q : ℕ) (hA : OracleBounded q A)
    (O O' : σ → (a : P.A) → PMF (P.B a × σ)) (s₀ : σ) (ε : ℝ) (hε : 0 ≤ ε)
    (hO : ∀ (a : P.A) (s : σ), letI : MeasurableSpace (P.B a × σ) := ⊤
      totalVariationDist (O s a).toMeasure (O' s a).toMeasure ≤ ε) :
    letI : MeasurableSpace X := ⊤
    totalVariationDist ((runProbabilisticOracle O A s₀).map Prod.fst).toMeasure
      ((runProbabilisticOracle O' A s₀).map Prod.fst).toMeasure ≤ q * ε := by
  classical
  let _ : MeasurableSpace X := ⊤
  refine ciSup_le fun E => ?_
  have h := advantage_map_runProbabilisticOracle_le O O' hε hO
    (fun p => decide (p.1 ∈ E.1)) A q hA s₀
  rwa [advantage, ← toReal_toMeasure_map_fst_apply, ← toReal_toMeasure_map_fst_apply] at h

end Cslib.Crypto.Framework
