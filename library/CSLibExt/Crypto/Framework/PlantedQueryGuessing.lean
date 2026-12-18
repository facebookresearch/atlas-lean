/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.IdenticalUntilBadRun
public import CSLibExt.Crypto.Framework.Monadic

/-!
# Planted-query guessing

A stateful oracle handler can latch a bad event at the first bad query of a designated *target*
kind. For `Q ≥ 1` and a program that asks at most `Q` target queries, the probability of that
event is at most `Q` times the success probability of a reduction that guesses the index of the
first bad target query: it draws `j` uniformly from `{0, …, Q - 1}`, runs the program up to its
target query number `j` (counted from `0`) against a handler that simulates the real one
faithfully until the bad event, and outputs that query, or no query if the program ends after at
most `j` target queries.

* `LazySampling.latchTargetBad isTarget isBad H`: the handler `H` with a Boolean flag beside its
  state, which a target query `q` (`isTarget q = true`) asked in a state `s` with
  `isBad q s = true` sets, and which then stays set.
* `OracleComp.stopAtTarget isTarget j c`: the program `c` run up to its target query number `j`,
  which it outputs (`some q`) without asking it, or `none` if `c` ends after at most `j` target
  queries.
* `LazySampling.identicalUntilBad_latchTargetBad_iff`: the latched handlers of `H` and `S` are
  identical until bad, the bad states being those whose flag is set, exactly when `S` answers
  every query from every state as `H` does, except a target query `q` asked in a state `s` with
  `isBad q s = true`.
* `toOuterMeasure_runCoinsStateful_latchTargetBad_le`: if the latched handlers of `H` and `S` are
  identical until bad and an oracle program with private coins asks at most `Q ≥ 1` target
  queries along every path, then the probability that its run against the latched `H` ends with
  the flag set is at most `Q` times the probability that the guessing reduction, run against `S`,
  outputs a query `q` in a state `s` with `isBad q s = true`.

## Implementation notes

The simulation is a handler `S` on the same states as `H`, and it is faithful when the latched
handlers are `IdenticalUntilBad`, the bad states being those whose flag is set. The budget counts
target queries only (`FreeM.CostBoundedWith isTarget`); with every query a target query it is
`FreeM.IsQueryBounded` (`FreeM.costBoundedWith_true_iff`). The reduction stops right before it
would ask the guessed query, so its run ends in the state in which that query is asked, the
state at which the latch reads `isBad`.

The proof splits the event that the flag is set by the index of the target query that sets it,
by induction on the program: when target query number `j` sets the flag, the run stopped at that
query ends with the flag still clear, at a query `q` in a state `s` with `isBad q s = true`.
These final states are good, so the runs against the latched `H` and the latched `S` give them
the same probability (`fundamentalLemmaGamePlaying`), and forgetting the flag of the latched `S`
gives the run against `S` (`LazySampling.map_runState_latchTargetBad`). Averaging over the
uniform index gives the factor `Q`.

Boneh and Shoup use this guessing reduction in the proof of Theorem 6.1, for a MAC adversary
whose verification queries are the target queries, a verification query being bad when the MAC
accepts it and the simulation rejecting every verification query, and again in the proof of
Theorem 9.1 for the decryption queries of a chosen-ciphertext adversary.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (§6.2, Theorem 6.1 and its
  proof, pp. 221–223; proof of Theorem 9.1, p. 364)][boneh2023graduate]
-/

@[expose] public section

open scoped ENNReal

namespace Cslib.Crypto.Framework

universe u v w

namespace LazySampling

variable {σ : Type*} {X : Type u} {Y : Type v}

/-- **Latching a bad event at bad target queries.** Let $H$ be a stateful oracle handler on states
$\Sigma$, with queries in $X$ and answers in $Y$: on a query $q$ in a state $s$ it returns a
distribution $H(s, q)$ on pairs of an answer and a next state. Let $T$ be a Boolean predicate on
queries, marking the target queries, and $\mathrm{isBad}(q, s)$ a Boolean predicate on a query
$q$ and a state $s$. The latched handler runs on pairs $(s, b)$ of a state $s$ and a Boolean flag
$b$: on a query $q$ in $(s, b)$ it draws $(a, s')$ from $H(s, q)$ and returns the answer $a$ with
the next state $(s', b')$, where $b'$ is true exactly when $b$ is true or $q$ is a target query
with $\mathrm{isBad}(q, s)$ true.

Source: introduced here. -/
noncomputable def latchTargetBad (isTarget : X → Bool) (isBad : X → σ → Bool)
    (H : σ → X → PMF (Y × σ)) (s : σ × Bool) (q : X) : PMF (Y × (σ × Bool)) :=
  (H s.1 q).map fun p => (p.1, (p.2, s.2 || (isTarget q && isBad q s.1)))

-- The mass of a latched step at an answer paired with a next state and a flag.
@[simp] theorem latchTargetBad_apply (isTarget : X → Bool) (isBad : X → σ → Bool)
    (H : σ → X → PMF (Y × σ)) (s : σ) (b : Bool) (q : X) (a : Y) (t : σ) (b' : Bool) :
    latchTargetBad isTarget isBad H (s, b) q (a, (t, b')) =
      if b' = (b || (isTarget q && isBad q s)) then H s q (a, t) else 0 := by
  rw [latchTargetBad, PMF.map_apply]
  split_ifs with hb
  · rw [tsum_eq_single (a, t)]
    · simp [hb]
    · intro p hp
      refine ite_eq_right fun h => hp ?_
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.symm h.2.1.symm
  · refine tsum_eq_zero_iff.mpr fun p => ite_eq_right fun h => ?_
    simp only [Prod.mk.injEq] at h
    exact hb h.2.2

/-- **Faithful simulation of a latched handler.** Let $H$ and $S$ be stateful oracle handlers on
states $\Sigma$, with queries in $X$ and answers in $Y$, let $T$ be a Boolean predicate on
queries, marking the target queries, and $\mathrm{isBad}(q, s)$ a Boolean predicate on a query
$q$ and a state $s$. Latch the bad event on both handlers: on a query $q$ in a pair $(s, b)$ of a
state and a Boolean flag, the latched handler answers as the handler does from $s$, and the next
flag is true exactly when $b$ is true or $q$ is a target query with $\mathrm{isBad}(q, s)$ true.
The two latched handlers are identical until bad, the bad states being those whose flag is true
(from every state whose flag is false, they give the same probability to every answer paired
with every next state whose flag is false, and from every state whose flag is true, neither gives
positive probability to a next state whose flag is false), if and only if $H(s, q) = S(s, q)$
for every state $s$ and every query $q$ such that $q$ is not a target query or
$\mathrm{isBad}(q, s)$ is false.

Source: derived here. -/
theorem identicalUntilBad_latchTargetBad_iff {isTarget : X → Bool} {isBad : X → σ → Bool}
    {H S : σ → X → PMF (Y × σ)} :
    IdenticalUntilBad {p : σ × Bool | p.2 = true} (latchTargetBad isTarget isBad H)
        (latchTargetBad isTarget isBad S) ↔
      ∀ s q, (isTarget q && isBad q s) = false → H s q = S s q := by
  constructor
  · intro h s q hq
    ext ⟨a, t⟩
    have := h.1 (s, false) (by simp) q a (t, false) (by simp)
    simpa [hq] using this
  · intro h
    refine ⟨fun s hs q a t ht => ?_, fun s hs q => ⟨fun a t ht => ?_, fun a t ht => ?_⟩⟩ <;>
    · obtain ⟨s, b⟩ := s
      obtain ⟨t, b'⟩ := t
      simp only [Set.mem_ofPred_eq, Bool.not_eq_true] at hs ht
      subst hs ht
      rw [latchTargetBad_apply]
      try rw [latchTargetBad_apply]
      cases hq : (isTarget q && isBad q s) <;> simp [h s q, hq]

-- Forgetting the flag of a latched run gives the run of the handler itself.
theorem map_runState_latchTargetBad {α : Type*} (isTarget : X → Bool) (isBad : X → σ → Bool)
    (H : σ → X → PMF (Y × σ)) (c : OracleComp X Y α) (s : σ) (b : Bool) :
    (runState (latchTargetBad isTarget isBad H) c (s, b)).map (fun p => (p.1, p.2.1)) =
      runState H c s := by
  induction c generalizing s b with
  | pure a => rw [runState, runState, PMF.pure_map]
  | liftBind q k ih =>
    rw [runState, runState, PMF.map_bind, latchTargetBad, PMF.bind_map]
    congr 1
    funext p
    exact ih p.1 p.2 _

-- One step of a latched run from a clear flag.
theorem runState_latchTargetBad_liftBind {α : Type*} (isTarget : X → Bool)
    (isBad : X → σ → Bool) (H : σ → X → PMF (Y × σ)) (q : X) (k : Y → OracleComp X Y α)
    (s : σ) :
    runState (latchTargetBad isTarget isBad H) (.liftBind q k) (s, false) =
      (H s q).bind fun p =>
        runState (latchTargetBad isTarget isBad H) (k p.1) (p.2, isTarget q && isBad q s) := by
  rw [runState, latchTargetBad, PMF.bind_map]
  rfl

end LazySampling

namespace OracleComp

variable {X : Type u} {Y : Type v} {α : Type w}

/-- **Running an oracle program up to a target query.** Let $T$ be a Boolean predicate on queries,
marking the target queries, $j$ a natural number, and $c$ an oracle program with queries in $X$,
answers in $Y$ and outputs in $\alpha$. The program obtained from $c$ asks the queries of $c$ and
continues as $c$ does on their answers until $c$ is about to ask its target query number $j$,
counted from $0$; it then stops without asking that query $q$, and outputs $q$. If $c$ ends after
at most $j$ target queries, it outputs none instead (its outputs are the queries in $X$ and the
extra value none). Queries that are not target queries are asked and not counted.

Source: introduced here. -/
def stopAtTarget (isTarget : X → Bool) : ℕ → OracleComp X Y α → OracleComp X Y (Option X)
  | _, .pure _ => .pure none
  | 0, .liftBind q k =>
    if isTarget q then .pure (some q) else .liftBind q fun a => stopAtTarget isTarget 0 (k a)
  | j + 1, .liftBind q k =>
    .liftBind q fun a => stopAtTarget isTarget (if isTarget q then j else j + 1) (k a)
termination_by structural _ c => c

theorem stopAtTarget_pure (isTarget : X → Bool) (j : ℕ) (a : α) :
    stopAtTarget isTarget j (.pure a : OracleComp X Y α) = .pure none := by
  cases j <;> rfl

theorem stopAtTarget_liftBind_of_target_zero {isTarget : X → Bool} {q : X}
    (hq : isTarget q = true) (k : Y → OracleComp X Y α) :
    stopAtTarget isTarget 0 (.liftBind q k) = .pure (some q) := by
  simp [stopAtTarget, hq]

theorem stopAtTarget_liftBind_of_target_succ {isTarget : X → Bool} {q : X}
    (hq : isTarget q = true) (j : ℕ) (k : Y → OracleComp X Y α) :
    stopAtTarget isTarget (j + 1) (.liftBind q k) =
      .liftBind q fun a => stopAtTarget isTarget j (k a) := by
  simp [stopAtTarget, hq]

theorem stopAtTarget_liftBind_of_not_target {isTarget : X → Bool} {q : X}
    (hq : isTarget q = false) (j : ℕ) (k : Y → OracleComp X Y α) :
    stopAtTarget isTarget j (.liftBind q k) =
      .liftBind q fun a => stopAtTarget isTarget j (k a) := by
  cases j <;> simp [stopAtTarget, hq]

end OracleComp

open LazySampling

variable {σ : Type*} {X : Type u} {Y : Type v}

private theorem tsum_mul_le_sum {ι : Type*} (μ : PMF ι) (f : ι → ℝ≥0∞) (g : ℕ → ι → ℝ≥0∞)
    (Q : ℕ) (h : ∀ i, f i ≤ ∑ j ∈ Finset.range Q, g j i) :
    ∑' i, μ i * f i ≤ ∑ j ∈ Finset.range Q, ∑' i, μ i * g j i := by
  calc ∑' i, μ i * f i ≤ ∑' i, μ i * ∑ j ∈ Finset.range Q, g j i :=
        tsum_le_tsum fun i => by gcongr; exact h i
    _ = ∑' i, ∑ j ∈ Finset.range Q, μ i * g j i := by simp_rw [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range Q, ∑' i, μ i * g j i :=
        Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable

/- A latched run from a clear flag, of a program asking at most `Q` target queries, ends with the
flag set with probability at most the sum over `j < Q` of the probabilities that the same run
stopped at target query number `j` ends with the flag clear at a query `q` in a state `s` with
`isBad q s = true`. -/
private theorem flag_le_sum_stopAtTarget {α : Type*} (isTarget : X → Bool)
    (isBad : X → σ → Bool) (H : σ → X → PMF (Y × σ)) (c : OracleComp X Y α) :
    ∀ (Q : ℕ) (s : σ), FreeM.CostBoundedWith isTarget (fun _ _ => True) Q c →
      (runState (latchTargetBad isTarget isBad H) c (s, false)).toOuterMeasure
          {p | p.2.2 = true} ≤
        ∑ j ∈ Finset.range Q,
          (runState (latchTargetBad isTarget isBad H) (OracleComp.stopAtTarget isTarget j c)
            (s, false)).toOuterMeasure
              {p | p.2.2 = false ∧ ∃ q, p.1 = some q ∧ isBad q p.2.1 = true} := by
  induction c with
  | pure a =>
    intro Q s _
    rw [runState, PMF.toOuterMeasure_pure_apply, ite_eq_right (by simp)]
    exact zero_le
  | liftBind q k ih =>
    intro Q s hc
    rw [runState_latchTargetBad_liftBind, PMF.toOuterMeasure_bind_apply]
    cases hT : isTarget q with
    | false =>
      have hk := (FreeM.costBoundedWith_liftBind_of_free hT Q).mp hc
      simp_rw [OracleComp.stopAtTarget_liftBind_of_not_target hT,
        runState_latchTargetBad_liftBind, PMF.toOuterMeasure_bind_apply, hT, Bool.false_and]
      exact tsum_mul_le_sum _ _ _ Q fun p => ih p.1 Q p.2 (hk p.1)
    | true =>
      obtain _ | Q := Q
      · exact absurd hc (FreeM.not_costBoundedWith_zero_of_costly hT)
      have hk := (FreeM.costBoundedWith_liftBind_of_costly hT Q).mp hc
      rw [Finset.sum_range_succ', OracleComp.stopAtTarget_liftBind_of_target_zero hT, runState,
        PMF.toOuterMeasure_pure_apply]
      cases hB : isBad q s with
      | false =>
        simp_rw [OracleComp.stopAtTarget_liftBind_of_target_succ hT,
          runState_latchTargetBad_liftBind, PMF.toOuterMeasure_bind_apply, hT, hB,
          Bool.and_false]
        exact (tsum_mul_le_sum (H s q) _ _ Q fun p => ih p.1 Q p.2 (hk p.1)).trans le_self_add
      | true =>
        rw [ite_eq_left ⟨rfl, q, rfl, hB⟩]
        calc _ ≤ (1 : ℝ≥0∞) := by
              rw [← PMF.tsum_coe (H s q)]
              exact tsum_le_tsum fun p => mul_le_of_le_one_right'
                ((MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
                  ((PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)))
          _ ≤ _ := le_add_self

/-- **Planted-query guessing bound.** Let $H$ and $S$ be stateful oracle handlers on states
$\Sigma$, with queries in $X$ and answers in $Y$: on a query $q$ in a state $s$, each returns a
distribution on pairs of an answer and a next state. Let $T$ be a Boolean predicate on queries,
marking the target queries, and $\mathrm{isBad}(q, s)$ a Boolean predicate on a query $q$ and a
state $s$. The latched handlers $H^{\flat}$ and $S^{\flat}$ run on pairs $(s, b)$ of a state and
a Boolean flag: on a query $q$ they answer as $H$ and $S$ do from $s$, and the next flag is true
exactly when $b$ is true or $q$ is a target query with $\mathrm{isBad}(q, s)$ true. Suppose that
$H^{\flat}$ and $S^{\flat}$ are identical until bad, the bad states being those whose flag is
true: from every state whose flag is false, they give the same probability to every answer
paired with every next state whose flag is false, and from every state whose flag is true,
neither gives positive probability to a next state whose flag is false.

Let $Q \ge 1$ be a natural number and $A$ an oracle program with private coins $r$, drawn from a
distribution $\rho$ on a set $R$, and outputs in a set $\alpha$, such that for every $r$ the
program $A_r$ asks at most $Q$ target queries along every path, whatever the answers; its other
queries are not counted. Let $\sigma_0$ be a state. The guessing reduction draws $j$ uniformly
from $\{0, \dots, Q - 1\}$ and $r$ from $\rho$, runs $A_r$ against $S$ from $\sigma_0$ until
$A_r$ is about to ask its target query number $j$, counted from $0$, and outputs that query $q$
without asking it, the state of $S$ being $s$ at that point; if $A_r$ ends after at most $j$
target queries, it outputs no query. Then the run that draws $r$ from $\rho$ and runs $A_r$
against $H^{\flat}$ from $(\sigma_0, \text{false})$ ends with the flag true with probability at
most $Q$ times the probability that the reduction outputs a query $q$ in a state $s$ with
$\mathrm{isBad}(q, s)$ true:

$$\Pr[\text{the flag ends true}] \le
Q \cdot \Pr[\text{the reduction outputs } q \text{ with } \mathrm{isBad}(q, s) \text{ true}].$$

The two event probabilities are taken under the outer measures of the distributions involved
(`PMF.toOuterMeasure`), without any measurability condition, and the inequality compares extended
nonnegative reals. The state, query, answer, output and coin sets need not be finite.

Source: derived here, generalizing the guessing argument in the proof of [Boneh and Shoup, *A
Graduate Course in Applied Cryptography* (§6.2, proof of Theorem 6.1,
pp. 222–223)][boneh2023graduate], which is given there for a MAC adversary whose verification
queries are the target queries, a verification query being bad when the MAC accepts it and the
simulation rejecting every verification query. -/
theorem toOuterMeasure_runCoinsStateful_latchTargetBad_le {α R : Type*} (isTarget : X → Bool)
    (isBad : X → σ → Bool) (H S : σ → X → PMF (Y × σ))
    (hS : IdenticalUntilBad {p : σ × Bool | p.2 = true} (latchTargetBad isTarget isBad H)
      (latchTargetBad isTarget isBad S))
    (Q : ℕ) [NeZero Q] (coins : PMF R) (A : R → OracleComp X Y α)
    (hA : ∀ r, FreeM.CostBoundedWith isTarget (fun _ _ => True) Q (A r)) (σ0 : σ) :
    (runCoinsStateful (latchTargetBad isTarget isBad H) coins A (σ0, false)).toOuterMeasure
        {p | p.2.2 = true} ≤
      Q * ((Cslib.Probability.PMF.uniformOfFintype (Fin Q)).bind fun j =>
        runCoinsStateful S coins (fun r => OracleComp.stopAtTarget isTarget j (A r))
          σ0).toOuterMeasure {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} := by
  set G : Set (Option X × (σ × Bool)) :=
    {p | p.2.2 = false ∧ ∃ q, p.1 = some q ∧ isBad q p.2.1 = true}
  set B : ℕ → R → OracleComp X Y (Option X) := fun j r => OracleComp.stopAtTarget isTarget j (A r)
  -- Split the bad event by the index of the target query that sets the flag, coin by coin.
  have h1 : (runCoinsStateful (latchTargetBad isTarget isBad H) coins A (σ0, false)).toOuterMeasure
        {p | p.2.2 = true} ≤
      ∑ j ∈ Finset.range Q,
        (runCoinsStateful (latchTargetBad isTarget isBad H) coins (B j) (σ0, false)).toOuterMeasure
          G := by
    simp only [runCoinsStateful, PMF.toOuterMeasure_bind_apply]
    exact tsum_mul_le_sum coins _ _ Q fun r =>
      flag_le_sum_stopAtTarget isTarget isBad H (A r) Q σ0 (hA r)
  -- These outcomes end with the flag clear, so the two latched runs agree on them.
  have h2 : ∀ j, (runCoinsStateful (latchTargetBad isTarget isBad H) coins (B j)
      (σ0, false)).toOuterMeasure G =
      (runCoinsStateful (latchTargetBad isTarget isBad S) coins (B j) (σ0, false)).toOuterMeasure
        G := by
    intro j
    have hgood := (fundamentalLemmaGamePlaying {p : σ × Bool | p.2 = true}
      (latchTargetBad isTarget isBad H) (latchTargetBad isTarget isBad S) hS (σ0, false)
      (by simp) coins (B j)).1
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ G
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      exact hgood p.1 p.2 (by simp [hp.1])
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
  -- Forgetting the flag of the latched simulation gives the simulation itself.
  have h3 : ∀ j, (runCoinsStateful (latchTargetBad isTarget isBad S) coins (B j)
      (σ0, false)).toOuterMeasure G ≤
      (runCoinsStateful S coins (B j) σ0).toOuterMeasure
        {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} := by
    intro j
    have hmap : (runCoinsStateful (latchTargetBad isTarget isBad S) coins (B j)
        (σ0, false)).map (fun p => (p.1, p.2.1)) = runCoinsStateful S coins (B j) σ0 := by
      rw [runCoinsStateful, runCoinsStateful, PMF.map_bind]
      congr 1
      funext r
      exact map_runState_latchTargetBad isTarget isBad S _ σ0 false
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.measure_mono fun p hp => hp.2
  -- The uniform guess turns the sum over the indices into `Q` times an average.
  have h4 : (Q : ℝ≥0∞) * ((Cslib.Probability.PMF.uniformOfFintype (Fin Q)).bind fun j =>
        runCoinsStateful S coins (B j) σ0).toOuterMeasure
          {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} =
      ∑ j ∈ Finset.range Q, (runCoinsStateful S coins (B j) σ0).toOuterMeasure
        {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true} := by
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
    rw [← Finset.mul_sum, ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne Q) (ENNReal.natCast_ne_top Q), one_mul]
    exact Fin.sum_univ_eq_sum_range (fun j => (runCoinsStateful S coins (B j) σ0).toOuterMeasure
      {p | ∃ q, p.1 = some q ∧ isBad q p.2 = true}) Q
  calc _ ≤ _ := h1
    _ = _ := Finset.sum_congr rfl fun j _ => h2 j
    _ ≤ _ := Finset.sum_le_sum fun j _ => h3 j
    _ = _ := h4.symm

end Cslib.Crypto.Framework
